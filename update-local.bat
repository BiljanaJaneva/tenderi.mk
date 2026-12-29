@echo off
rem Fetches the contracts from this computer and pushes data.json to GitHub.
rem Details: README.md. Log: update-local.log
setlocal
cd /d "%~dp0"
set PYTHONUTF8=1
set LOG=update-local.log
echo Working, this can take up to 10 minutes...
echo ==== %DATE% %TIME% ==== > "%LOG%"

git pull --rebase --autostash -X theirs >> "%LOG%" 2>&1 || goto fail
py -3 -m pip install -q requests certifi cryptography tzdata >> "%LOG%" 2>&1 || goto fail
py -3 fetch_tenders.py >> "%LOG%" 2>&1 || goto fail

git add data.json >> "%LOG%" 2>&1 || goto fail
git diff --cached --quiet && goto push
git -c user.name="tenderi-local" -c user.email="tenderi-local@users.noreply.github.com" commit -m "Local data update" >> "%LOG%" 2>&1 || goto fail

:push
git push >> "%LOG%" 2>&1 || goto fail
echo OK >> "%LOG%"
echo Done.
exit /b 0

:fail
echo FAILED >> "%LOG%"
echo Failed. Open update-local.log for details.
exit /b 1
