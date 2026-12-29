#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
fetch_tenders.py - презема склучени договори на министерствата за data.json.

Извори, по редослед:
  1. ЕСЈН во живо    https://e-nabavki.gov.mk/PublicAccess/home.aspx#/contracts/0
  2. data.gov.mk     официјалниот сет на Бирото за јавни набавки (CC0), по години
  3. папка import/   CSV извезен од ЕСЈН со „Преземи во CSV“, или JSON

Ако ЕСЈН одговори, тој е доволен. Ако одбие (403) или е недостапен, договорите
од 2. и 3. се спојуваат со постоечките во data.json.

* ПОЛНО преземање од ЕСЈН: првиот пат, на секои 7 дена, или со --full.
* ДНЕВНО: само договорите објавени во последните RECENT_DAYS дена.
* Ако нема ништо ново или нешто не успее, data.json НЕ се менува.

При 403 скриптата не пробува повторно и не се претставува како прелистувач:
одбивањето е одлука на ЕСЈН. Затоа постојат изворите 2 и 3.
"""

import argparse
import csv
import hashlib
import io
import json
import os
import re
import socket
import ssl
import sys
import tempfile
import time
from collections import defaultdict
from datetime import datetime, timedelta
from pathlib import Path
from zoneinfo import ZoneInfo

import certifi
import requests

# ------------------------------------------------------------------ поставки
BASE_URL = os.environ.get("ESJN_BASE_URL", "https://e-nabavki.gov.mk").rstrip("/")
API_URL = BASE_URL + "/Services/Contracts.asmx/GetContractsGridData"
SOURCE_PAGE = "https://e-nabavki.gov.mk/PublicAccess/home.aspx#/contracts/0"
HOME_URL = BASE_URL + "/PublicAccess/home.aspx"
DATAGOV_URL = os.environ.get("DATAGOV_BASE_URL", "https://data.gov.mk").rstrip("/")
DATAGOV_DATASET = "skluceni-dogovori-za-javni-nabavki-bjn"
ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT / "data.json"
IMPORT_DIR = ROOT / "import"

START_YEAR = 2024          # прва година што се следи
PAGE_SIZE = 1000           # записи по барање
RECENT_DAYS = 45           # прозорец за дневното преземање
FULL_EVERY_DAYS = 7        # на колку дена се презема сè одново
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


class Blocked(RuntimeError):
    """ЕСЈН одговори, но го одби барањето (401/403/429)."""


def log(message):
    print(f"[{datetime.now(TZ):%H:%M:%S}] {message}", flush=True)


def warn(message):
    """Предупредување што се гледа и на страницата на GitHub Actions."""
    log(message)
    if os.environ.get("GITHUB_ACTIONS"):
        print(f"::warning::{message}", flush=True)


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
    """Сесија со заглавијата што ги праќа и самата страница на ЕСЈН."""
    repo = os.environ.get("GITHUB_REPOSITORY")
    contact = f"; +https://github.com/{repo}" if repo else ""
    session = requests.Session()
    session.headers.update({
        # Вистинито претставување: кој сме и каде може да нè најдат
        "User-Agent": f"mk-tender-dashboard/1.1 (public procurement dashboard{contact})",
        "Accept-Language": "mk-MK,mk;q=0.9,en;q=0.7",
    })
    return session


def request(session, method, url, **kwargs):
    """Барање со повторни обиди. При 401/403/429 веднаш прекинува."""
    last_error = None
    for attempt in range(1, MAX_RETRIES + 1):
        try:
            response = session.request(method, url, timeout=TIMEOUT, **kwargs)
            if response.status_code in (401, 403, 429):
                server = response.headers.get("Server", "непознат")
                detail = clean(re.sub(r"<[^>]+>", " ", response.text))[:200]
                log(f"HTTP {response.status_code}, сервер: {server}, одговор: {detail or 'празен'}")
                raise Blocked(f"HTTP {response.status_code} од {url}")
            response.raise_for_status()
            return response
        except requests.exceptions.SSLError as error:
            last_error = error
            if session.verify is True and "local issuer" in str(error):
                log("Недостасува меѓусертификат, го преземам...")
                session.verify = bundle_with_missing_intermediate(
                    requests.utils.urlparse(url).hostname)
                continue
        except requests.RequestException as error:
            last_error = error
        if attempt < MAX_RETRIES:
            wait = 5 * 2 ** (attempt - 1)      # 5, 10, 20 секунди
            log(f"Обид {attempt} не успеа ({last_error}). Повторно по {wait} с.")
            time.sleep(wait)
    raise RuntimeError(f"Нема исправен одговор: {last_error}")


def open_esjn():
    """Ја отвора почетната страница за да ги добие cookies, како секој посетител."""
    session = make_session()
    request(session, "GET", HOME_URL, headers={"Accept": "text/html,*/*;q=0.8"})
    log(f"Почетната страница е отворена, cookies: {len(session.cookies)}.")
    session.headers.update({
        "Accept": "application/json, text/javascript, */*; q=0.01",
        "Origin": BASE_URL,
        "Referer": HOME_URL,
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

    try:
        payload = request(session, "POST", API_URL, data=form).json()
        return payload["data"], int(payload["recordsFiltered"])
    except (ValueError, KeyError, TypeError) as error:
        raise RuntimeError(f"ЕСЈН врати неочекуван одговор: {error}") from error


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
    # CSV од ЕСЈН користи знак NUL за празно поле
    return re.sub(r"\s+", " ", str(text or "").replace("\0", "")).strip()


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


def notice_number(value):
    """„00212/2023“ и „212/2023“ се ист оглас."""
    return re.sub(r"^0+(?=\d)", "", clean(value))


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
        "id": row.get("Id") or "",
        "entityId": row.get("EntityId") or "",
        "date": day,
        "year": int(day[:4]),
        "month": int(day[5:7]),
        "ministry": ministry,
        "authority": authority,
        "subject": clean(row.get("Subject")),
        "supplier": clean(row.get("VendorName") or row.get("PersonInCharge")),
        "amount": round(float(row.get("ContractPrice") or 0), 2),
        "procedure": row.get("ProcedureName") or PROCEDURES.get(code, f"Друга постапка ({code})"),
        # ЕСЈН го објавува бројот на огласот, не деловодниот број на договорот
        "contractNumber": notice_number(row.get("DecisionNumber")),
        # деловоден број: го има само во CSV, не и во табелата на ЕСЈН
        "contractRef": clean(row.get("ContractNumber")),
        "terminated": bool(row.get("IsTerminated")),
    }


# ---------------------------------------------------- CSV / JSON од фајл
def decode(raw):
    """ЕСЈН извезува UTF-16; Excel и други алатки знаат да сменат кодирање."""
    if raw[:2] in (b"\xff\xfe", b"\xfe\xff"):
        return raw.decode("utf-16")
    try:
        return raw.decode("utf-8-sig")
    except UnicodeDecodeError:
        return raw.decode("cp1251")


def parse_export(raw, name):
    """Содржина на CSV од ЕСЈН / data.gov.mk, или JSON -> записи за data.json."""
    text = decode(raw)
    if text.lstrip()[:1] in ("{", "["):
        data = json.loads(text)
        rows = data.get("contracts", []) if isinstance(data, dict) else data
        # исто проверување како за секој друг извор
        records = [normalize({
            "Id": c.get("id"), "EntityId": c.get("entityId"),
            "ContractingInstitutionName": c.get("authority") or c.get("ministry"),
            "ContractDate": c.get("date"), "Subject": c.get("subject"),
            "VendorName": c.get("supplier"), "ContractPrice": c.get("amount"),
            "ProcedureName": clean(c.get("procedure")) or "Непозната",
            "DecisionNumber": c.get("contractNumber"),
            "ContractNumber": c.get("contractRef"), "IsTerminated": c.get("terminated"),
        }) for c in rows]
        total = len(rows)
    else:
        delimiter = max(";,\t", key=text.split("\n", 1)[0].count)
        # newline="" и замена на NUL: csv модулот не ги сака во сите верзии
        reader = csv.DictReader(io.StringIO(text.replace("\0", ""), newline=""),
                                delimiter=delimiter)
        needed = {"ContractingInstitutionName", "ContractDate", "ContractPrice"}
        missing = needed - set(reader.fieldnames or [])
        if missing:
            raise ValueError(f"{name}: недостасуваат колони {', '.join(sorted(missing))}")
        records, total = [], 0
        for row in reader:
            total += 1
            if not re.match(r"\d{4}-\d{2}-\d{2}", clean(row["ContractDate"])):
                raise ValueError(f"{name}: датумот „{row['ContractDate']}“ не е во форматот на ЕСЈН. "
                                 "Прикачи го изворниот фајл, без зачувување во Excel.")
            row["ProcedureName"] = clean(row.get("ProcedureName")) or "Непозната"
            row["DecisionNumber"] = row.get("ProcessNumber")
            row["IsTerminated"] = clean(row.get("ContractTermination")).lower() == "да"
            records.append(normalize(row))
    records = [c for c in records if c]
    log(f"{name}: {total} договори, од нив {len(records)} на министерства.")
    return records


def from_datagov(known):
    """
    Годишните CSV фајлови на Бирото за јавни набавки. Се преземаат само ако се
    нови или изменети (секој е околу 30 MB). Враќа (записи, нова состојба).
    """
    session = make_session()
    package = request(session, "GET", f"{DATAGOV_URL}/api/3/action/package_show",
                      params={"id": DATAGOV_DATASET}).json()["result"]
    records, state = [], dict(known)
    for item in package["resources"]:
        years = re.findall(r"20\d{2}", item.get("name") or "")
        if str(item.get("format")).upper() != "CSV" or not years:
            continue
        version = item.get("last_modified") or item.get("created") or ""
        if int(years[-1]) < START_YEAR or state.get(item["id"]) == version:
            continue
        name = f"data.gov.mk {years[-1]}"
        log(f"{name}: преземам...")
        records += parse_export(request(session, "GET", item["url"]).content, name)
        state[item["id"]] = version
    return records, state


def from_import_dir(known):
    """Фајлови од import/ што сè уште не се обработени. Враќа (списоци по фајл, состојба)."""
    batches, state = [], dict(known)
    files = sorted(IMPORT_DIR.glob("*")) if IMPORT_DIR.is_dir() else []
    for path in files:
        if path.suffix.lower() not in (".csv", ".json"):
            continue
        raw = path.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()[:16]
        if digest in state:
            continue
        try:
            batch = parse_export(raw, f"import/{path.name}")
        except (ValueError, KeyError, TypeError, AttributeError) as error:
            warn(f"import/{path.name} е прескокнат: {error}")
            continue
        batches.append((max((c["date"] for c in batch), default=""), batch))
        state[digest] = path.name
    batches.sort(key=lambda item: item[0])         # постарите извози прво
    return [batch for _, batch in batches], state


# ------------------------------------------------------------------ спојување
def group_key(c):
    """Договори од ист оглас, датум, орган и добитник одат во иста група."""
    # само букви и бројки: CSV извозот ги брише наводниците, табелата не
    parts = (c["contractNumber"] or c["subject"], c["authority"], c["supplier"])
    return (c["date"], *(re.sub(r"\W+", "", part.lower()) for part in parts))


def grouped(contracts):
    groups = defaultdict(list)
    for c in contracts:
        groups[group_key(c)].append(c)
    return groups


def merge(old, new, complete=False):
    """
    Спојува два списока без дупликати, иако доаѓаат од различни извори.
    Во една група новите записи ги заменуваат старите, освен ако се помалку:
    тогаш новиот извор е делумен и се додава само тоа што недостасува.
    Со complete=True новите се целосни и од старите не се додава ништо.
    """
    result = grouped(old)
    for key, fresh in grouped(new).items():
        before = result.get(key, [])
        rest = list(before)
        for c in fresh:
            twin = next((o for o in rest if abs(o["amount"] - c["amount"]) < 0.01), None)
            if twin:                               # зачувај врска и деловоден број
                rest.remove(twin)
                for field in ("id", "entityId", "contractRef"):
                    c[field] = c.get(field) or twin.get(field, "")
        result[key] = fresh if complete or len(fresh) >= len(before) else fresh + rest
    return [c for group in result.values() for c in group]


# ------------------------------------------------------------------ data.json
def load_existing():
    """(заглавие, договори); празно ако фајлот го нема или е оштетен."""
    try:
        data = json.loads(OUTPUT.read_text(encoding="utf-8"))
        contracts = data.pop("contracts")
        for c in contracts:
            c["contractNumber"] = notice_number(c["contractNumber"])
            c.setdefault("contractRef", "")
            group_key(c)
        return data, contracts
    except FileNotFoundError:
        return {}, []
    except (ValueError, KeyError, TypeError, AttributeError) as error:
        log(f"Постоечкиот data.json не е читлив ({error}); почнувам од почеток.")
        return {}, []


def save(contracts, state):
    """Запишува во привремен фајл, па го заменува стариот одеднаш."""
    contracts = sorted(contracts, key=lambda c: (
        c["date"], c["contractNumber"], c["supplier"], c["amount"], c["id"]), reverse=True)
    header = {
        "lastUpdated": datetime.now(TZ).isoformat(timespec="seconds"),
        "source": "ЕСЈН - Електронски систем за јавни набавки",
        "sourceUrl": SOURCE_PAGE,
        "count": len(contracts),
        "state": state,        # што е веќе преземено; страницата не го користи
    }
    # еден договор по ред: мали и читливи разлики во git
    lines = ",\n".join(json.dumps(c, ensure_ascii=False, separators=(",", ":"))
                       for c in contracts)
    text = json.dumps(header, ensure_ascii=False)[:-1] + ', "contracts": [\n' + lines + "\n]}\n"
    json.loads(text)                       # последна проверка пред запишување
    temp = OUTPUT.with_suffix(".json.tmp")
    temp.write_text(text, encoding="utf-8", newline="\n")
    os.replace(temp, OUTPUT)


# ------------------------------------------------------------------ извршување
def from_esjn(full, existing):
    """Договори директно од ЕСЈН."""
    today = datetime.now(TZ).date()
    session = open_esjn()
    if full:
        log("ЕСЈН: полно преземање (околу 5-10 минути).")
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

    fresh = [c for c in map(normalize, raw) if c]
    log(f"ЕСЈН: {len(raw)} записи, од нив {len(fresh)} на министерства.")
    if not fresh:
        raise RuntimeError("Нема ниту еден договор на министерство - сомнителен одговор.")
    if full and len(fresh) < len(existing) * MIN_KEEP_RATIO:
        raise RuntimeError(f"Само {len(fresh)} записи наспроти постоечки {len(existing)}.")
    return fresh


def run(force_full):
    header, existing = load_existing()
    state = header.get("state") or {}
    today = datetime.now(TZ).date()

    # 1. ЕСЈН во живо
    last_full = state.get("esjnFull") or "2000-01-01"
    full = force_full or last_full <= (today - timedelta(days=FULL_EVERY_DAYS)).isoformat()
    try:
        fresh = from_esjn(full, existing)
        if full:
            # полното преземање е целосната вистина; од старото остануваат само
            # деловодните броеви и врските
            keys = set(grouped(fresh))
            existing = [c for c in existing if group_key(c) in keys]
            state["esjnFull"] = today.isoformat()
            result = merge(existing, fresh, complete=True)
        else:
            result = merge(existing, fresh)
        save(result, state)
        log(f"Зачувано од ЕСЈН: {len(result)} договори.")
        return
    except Exception as error:             # noqa: BLE001
        reason = ("ЕСЈН го одби пристапот од овој сервер" if isinstance(error, Blocked)
                  else "ЕСЈН не е достапен")
        warn(f"{reason} ({error}). Продолжувам со data.gov.mk и import/.")

    # 2. и 3. резервни извори
    fresh = []
    if state.get("esjnFull"):
        log("Веќе има целосни податоци од ЕСЈН, data.gov.mk не е потребен.")
    else:
        try:
            records, state["datagov"] = from_datagov(state.get("datagov") or {})
            fresh = merge(fresh, records)
        except Exception as error:         # noqa: BLE001
            warn(f"data.gov.mk не е достапен ({error}).")
    batches, state["imported"] = from_import_dir(state.get("imported") or {})
    for batch in batches:                  # еден по еден: периодите смеат да се преклопуваат
        fresh = merge(fresh, batch)

    if fresh:
        result = merge(existing, fresh)
        save(result, state)
        log(f"Зачувано од резервните извори: {len(result)} договори, најнов од "
            f"{max(c['date'] for c in result)}.")
    elif existing:
        warn("Нема нови податоци. data.json не е изменет, најнов договор од "
             f"{max(c['date'] for c in existing)}. Додај нов CSV од ЕСЈН во папката import.")
    else:
        raise RuntimeError("Ниту еден извор не врати податоци.")


def main():
    parser = argparse.ArgumentParser(description="Презема склучени договори на министерствата.")
    parser.add_argument("--full", action="store_true", help="преземи сè од почеток од ЕСЈН")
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
