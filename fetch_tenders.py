#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
fetch_tenders.py - презема склучени договори на министерствата од ЕСЈН.

Извор:  https://e-nabavki.gov.mk/PublicAccess/home.aspx#/contracts/0
        (јавната табела „Склучени договори“, без најава)
Излез:  data.json - го чита index.html

Како работи
-----------
* ПОЛНО преземање: сите договори од START_YEAR до денес. Се прави кога нема
  data.json, секој понеделник, или со:  python fetch_tenders.py --full
* ДНЕВНО преземање: само договорите објавени во последните RECENT_DAYS дена,
  кои се додаваат на постоечките. Така не го оптоваруваме ЕСЈН без потреба.
* Ако нешто не успее, data.json НЕ се менува и скриптата завршува со код 1.

Забелешка: ова е интерната адреса што ја користи самата страница на ЕСЈН, а не
официјално документиран API. Ако ЕСЈН ја смени, треба да се прилагоди fetch_page().
"""

import argparse
import json
import os
import re
import socket
import ssl
import sys
import tempfile
import time
from datetime import datetime, timedelta
from pathlib import Path
from zoneinfo import ZoneInfo

import certifi
import requests

# ------------------------------------------------------------------ поставки
BASE_URL = os.environ.get("ESJN_BASE_URL", "https://e-nabavki.gov.mk").rstrip("/")
API_URL = BASE_URL + "/Services/Contracts.asmx/GetContractsGridData"
SOURCE_PAGE = "https://e-nabavki.gov.mk/PublicAccess/home.aspx#/contracts/0"
OUTPUT = Path(__file__).resolve().parent / "data.json"

START_YEAR = 2024          # прва година што се следи
PAGE_SIZE = 1000           # записи по барање
RECENT_DAYS = 45           # прозорец за дневното преземање
PAUSE_SECONDS = 0.5        # пауза меѓу барањата
MAX_RETRIES = 4            # обиди по барање
TIMEOUT = (20, 120)        # секунди: (поврзување, одговор)
MIN_KEEP_RATIO = 0.8       # полно преземање со <80% од старите записи е сомнително
TZ = ZoneInfo("Europe/Skopje")

# Шифри за вид на постапка, како што ги прикажува ЕСЈН
PROCEDURES = {
    1: "Отворена постапка",
    2: "Ограничена постапка",
    3: "Постапка со преговарање со претходно објавување на оглас",
    4: "Конкурентен дијалог",
    5: "Барање за прибирање понуди",
    6: "Конкурс за избор на идејно решение",
    7: "Постапка со преговарање без претходно објавување на оглас",
    8: "Доделување на договор за категорија на услуги 17-27",
    9: "Квалификациски систем",
    10: "Доделување на договор согласно член 10-а",
    13: "Набавки од мала вредност",
    14: "Поедноставена отворена постапка",
    15: "Конкурентна постапка со преговарање",
    16: "Партнерство за иновации",
    17: "Посебни услуги",
    18: "Јавни набавки меѓу договорни органи",
    19: "Набавки под праговите",
    20: "Посебни услуги (под 10.000/20.000 евра)",
    21: "Набавки од мала вредност - еПазар",
}

# Колоните што ги очекува табелата на ЕСЈН
GRID_COLUMNS = [
    "DecisionNumber", "ContractingInstitutionName", "Subject", "TypeOfContract",
    "TypeOfProcedure", "ContractDate", "VendorName", "EstimatedPrice",
    "ContractPrice", "DatePublished",
]


def log(message):
    print(f"[{datetime.now(TZ):%H:%M:%S}] {message}", flush=True)


# ---------------------------------------------------------------- поврзување
def is_issued_by(cert, issuer):
    from cryptography.exceptions import InvalidSignature
    try:
        cert.verify_directly_issued_by(issuer)
        return True
    except (ValueError, TypeError, InvalidSignature):
        return False


def bundle_with_missing_intermediate(host, port=443):
    """
    Некои сервери не го праќаат меѓусертификатот. Прелистувачите сами го
    наоѓаат, Python не. Тука го преземаме од адресата запишана во сертификатот
    на серверот. Проверката НЕ се исклучува: меѓусертификатот се прифаќа само
    ако е потпишан од доверлив издавач од certifi.
    """
    from cryptography import x509
    from cryptography.hazmat.primitives.serialization import Encoding
    from cryptography.x509.oid import AuthorityInformationAccessOID as AIA

    probe = ssl.create_default_context()
    probe.check_hostname = False
    probe.verify_mode = ssl.CERT_NONE      # само за читање на сертификатот
    with socket.create_connection((host, port), timeout=20) as raw:
        with probe.wrap_socket(raw, server_hostname=host) as tls:
            cert = x509.load_der_x509_certificate(tls.getpeercert(binary_form=True))

    chain = []
    for _ in range(3):
        if cert.issuer == cert.subject:
            break
        try:
            aia = cert.extensions.get_extension_for_class(x509.AuthorityInformationAccess)
        except x509.ExtensionNotFound:
            break
        urls = [d.access_location.value for d in aia.value
                if d.access_method == AIA.CA_ISSUERS]
        if not urls:
            break
        body = requests.get(urls[0], timeout=20).content
        try:
            cert = x509.load_der_x509_certificate(body)
        except ValueError:
            cert = x509.load_pem_x509_certificate(body)
        if cert.issuer == cert.subject:    # root не додаваме: мора да е во certifi
            break
        chain.append(cert)

    if not chain:
        raise RuntimeError("Меѓусертификатот не може да се најде.")

    # секој мора да е потпишан од следниот, а последниот од доверлив root
    for child, parent in zip(chain, chain[1:]):
        child.verify_directly_issued_by(parent)
    roots = x509.load_pem_x509_certificates(Path(certifi.where()).read_bytes())
    if not any(is_issued_by(chain[-1], root) for root in roots):
        raise RuntimeError("Меѓусертификатот не е од доверлив издавач.")
    extra = b"".join(c.public_bytes(Encoding.PEM) for c in chain)
    handle, path = tempfile.mkstemp(suffix=".pem")
    with os.fdopen(handle, "wb") as f:
        f.write(Path(certifi.where()).read_bytes() + b"\n" + extra)
    return path


def make_session():
    session = requests.Session()
    session.headers.update({
        "User-Agent": "Mozilla/5.0 (compatible; mk-tender-dashboard/1.0)",
        "Accept": "application/json, text/javascript, */*; q=0.01",
        "X-Requested-With": "XMLHttpRequest",
    })
    return session


def fetch_page(session, filters, start):
    """Презема една страница; враќа (записи, вкупен број)."""
    search = {
        "ContractingInstitutionName": "", "VendorMB": "", "ProcessNumber": "",
        "PeriodFrom": "", "PeriodTo": "", "DateContractFrom": "",
        "DateContractTo": "", "Subject": "", "ProcureInChargePerson": "",
        "TypeOfPublicContracts": "", "TypeOfProcedure": "",
        "TypeOfQuartalEvidenceContract": "", "SpecialServicesCategory": "",
        "OfferType": "", "IsTerminated": "", "BeneficialOwnerFullName": "",
        "BeneficialOwnerStage": "",
        "ShowQuartalEvidenceContracts": "0",   # без кварталните евиденции
    }
    search.update(filters)

    form = {
        "draw": "1", "start": str(start), "length": str(PAGE_SIZE),
        "search[value]": "", "search[regex]": "false",
        # растечки по датум на објава: нов запис не ги поместува страниците
        "order[0][column]": str(GRID_COLUMNS.index("DatePublished")),
        "order[0][dir]": "asc",
        "Discriminator": json.dumps(search, ensure_ascii=False),
    }
    for i, name in enumerate(GRID_COLUMNS):
        form[f"columns[{i}][data]"] = name
        form[f"columns[{i}][name]"] = ""
        form[f"columns[{i}][searchable]"] = "true"
        form[f"columns[{i}][orderable]"] = "true"
        form[f"columns[{i}][search][value]"] = ""
        form[f"columns[{i}][search][regex]"] = "false"

    last_error = None
    for attempt in range(1, MAX_RETRIES + 1):
        try:
            response = session.post(API_URL, data=form, timeout=TIMEOUT)
            response.raise_for_status()
            payload = response.json()
            return payload["data"], int(payload["recordsFiltered"])
        except requests.exceptions.SSLError as error:
            last_error = error
            if session.verify is True and "local issuer" in str(error):
                log("Недостасува меѓусертификат, го преземам...")
                session.verify = bundle_with_missing_intermediate(
                    requests.utils.urlparse(API_URL).hostname)
                continue
        except (requests.RequestException, ValueError, KeyError, TypeError) as error:
            last_error = error
        if attempt < MAX_RETRIES:
            wait = 5 * 2 ** (attempt - 1)      # 5, 10, 20 секунди
            log(f"Обид {attempt} не успеа ({last_error}). Повторно по {wait} с.")
            time.sleep(wait)
    raise RuntimeError(f"ЕСЈН не одговори правилно: {last_error}")


def fetch_all(session, filters, label):
    """Ги презема сите страници за даден филтер и проверува дали се комплетни."""
    rows, start, total = {}, 0, 1
    while start < total:
        page, total = fetch_page(session, filters, start)
        if not page and start < total:
            raise RuntimeError(f"{label}: празна страница на позиција {start}.")
        rows.update({row["Id"]: row for row in page})
        start += PAGE_SIZE
        log(f"{label}: {min(start, total)}/{total}")
        time.sleep(PAUSE_SECONDS)
    if len(rows) < total * 0.99:
        raise RuntimeError(f"{label}: добиени {len(rows)} од {total} записи.")
    return list(rows.values())


# ------------------------------------------------------------- стандардизација
def clean(text):
    return re.sub(r"\s+", " ", str(text or "")).strip()


def ministry_name(authority):
    """
    Го враќа министерството, без разлика како е запишан органот:
      „Министерство за финансии - Управа за јавни приходи“ -> Министерство за финансии
      „МИНИСТЕРСТВО ЗА СПОРТ“                              -> Министерство за спорт
      „Министерство за внатрешни работи на РСМ“            -> Министерство за внатрешни работи
    Враќа None ако органот не е министерство.
    """
    match = re.search(r"министерство за\s+(.+)", clean(authority), re.IGNORECASE)
    if not match:
        return None
    name = match.group(1).lower()
    # отсечи орган во состав: „ - ...“, „-биро ...“, „, управа ...“
    name = re.split(r"\s+[-–]\s*|[-–]\s+|[-–,]\s*(?=(?:биро|управа|сектор|државен|инспекторат)\b)",
                    name)[0]
    name = re.sub(r"\s+на\s+(рсм|рм|република\s+(северна\s+)?македонија)\b.*$", "", name)
    name = name.strip(" ,.-–")
    return f"Министерство за {name}" if name else None


def normalize(row):
    """Запис од ЕСЈН -> запис за data.json (или None ако не е за нас)."""
    authority = clean(row.get("ContractingInstitutionName"))
    ministry = ministry_name(authority)
    day = str(row.get("ContractDate") or "")[:10]
    if not ministry or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", day):
        return None
    if int(day[:4]) < START_YEAR:
        return None
    code = row.get("TypeOfProcedure")
    return {
        "id": row["Id"],
        "entityId": row.get("EntityId") or "",
        "date": day,
        "year": int(day[:4]),
        "month": int(day[5:7]),
        "ministry": ministry,
        "authority": authority,
        "subject": clean(row.get("Subject")),
        "supplier": clean(row.get("VendorName") or row.get("PersonInCharge")),
        "amount": round(float(row.get("ContractPrice") or 0), 2),
        "procedure": PROCEDURES.get(code, f"Друга постапка ({code})"),
        # ЕСЈН го објавува бројот на огласот, не деловодниот број на договорот
        "contractNumber": clean(row.get("DecisionNumber")),
        "terminated": bool(row.get("IsTerminated")),
    }


# ------------------------------------------------------------------ data.json
def load_existing():
    """Постоечките записи по id; празно ако фајлот го нема или е оштетен."""
    try:
        data = json.loads(OUTPUT.read_text(encoding="utf-8"))
        return {c["id"]: c for c in data["contracts"]}
    except FileNotFoundError:
        return {}
    except (ValueError, KeyError, TypeError) as error:
        log(f"Постоечкиот data.json не е читлив ({error}); следува полно преземање.")
        return {}


def save(contracts):
    """Запишува во привремен фајл, па го заменува стариот одеднаш."""
    contracts = sorted(contracts, key=lambda c: (c["date"], c["id"]), reverse=True)
    header = {
        "lastUpdated": datetime.now(TZ).isoformat(timespec="seconds"),
        "source": "ЕСЈН - Електронски систем за јавни набавки",
        "sourceUrl": SOURCE_PAGE,
        "count": len(contracts),
    }
    # еден договор по ред: мали и читливи разлики во git
    lines = ",\n".join(json.dumps(c, ensure_ascii=False, separators=(",", ":"))
                       for c in contracts)
    text = json.dumps(header, ensure_ascii=False)[:-1] + ', "contracts": [\n' + lines + "\n]}\n"
    json.loads(text)                       # последна проверка пред запишување
    temp = OUTPUT.with_suffix(".json.tmp")
    temp.write_text(text, encoding="utf-8")
    os.replace(temp, OUTPUT)


def run(full):
    today = datetime.now(TZ).date()
    existing = load_existing()
    full = full or not existing or today.weekday() == 0
    session = make_session()

    if full:
        log("Полно преземање (првиот пат трае околу 5-10 минути).")
        raw = []
        for year in range(START_YEAR, today.year + 1):
            raw += fetch_all(session, {
                "DateContractFrom": f"01.01.{year}",
                "DateContractTo": f"31.12.{year}",
            }, str(year))
    else:
        since = today - timedelta(days=RECENT_DAYS)
        raw = fetch_all(session, {
            "PeriodFrom": f"{since:%d.%m.%Y}",
            "PeriodTo": f"{today:%d.%m.%Y}",
        }, f"Објавени од {since:%d.%m.%Y}")

    fresh = {c["id"]: c for c in map(normalize, raw) if c}
    log(f"Преземени {len(raw)} записи, од нив {len(fresh)} на министерства.")

    if not fresh:
        raise RuntimeError("Нема ниту еден договор на министерство - сомнителен одговор.")
    if full and len(fresh) < len(existing) * MIN_KEEP_RATIO:
        raise RuntimeError(f"Само {len(fresh)} записи наспроти постоечки {len(existing)}.")

    result = fresh if full else {**existing, **fresh}
    save(result.values())
    log(f"Зачувано: {len(result)} договори, {len(set(result) - set(existing))} нови.")


def main():
    parser = argparse.ArgumentParser(description="Презема склучени договори од ЕСЈН.")
    parser.add_argument("--full", action="store_true", help="преземи сè од почеток")
    args = parser.parse_args()
    try:
        run(args.full)
    except Exception as error:             # noqa: BLE001 - намерно фаќаме сè
        log(f"ГРЕШКА: {error}")
        log("data.json не е изменет.")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
