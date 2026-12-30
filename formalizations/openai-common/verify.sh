#!/usr/bin/env bash
# Rebuild the specified independent theorem package(s) without touching the
# parent project's toolchain, Lake files, or current build.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="${1:?usage: verify.sh /fresh/workspace /package [more packages...]}"
shift
test "$#" -gt 0
mkdir -p "$ROOT"; ROOT="$(cd "$ROOT" && pwd)"
test ! -e "$ROOT/upstream" && test ! -e "$ROOT/check" || { echo 'Use a fresh workspace'; exit 1; }
SRC=()
for p in "$@"; do SRC+=("$(cd "$p" && pwd)"); done
UPSTREAM=0364b3e06d1c3b91010358658966a9ae79491f15
MATHLIB=d13f23b723b8a846827a245b89c10fc7d3f11612
lean --version | grep -q 'version 4.34.1' || { echo 'Select leanprover/lean4:v4.34.1 first'; exit 1; }
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p "$ROOT/upstream" "$ROOT/check"
if [[ -n "${OPENAI_SOURCE_CACHE:-}" ]]; then
  test "$(git -C "$OPENAI_SOURCE_CACHE" rev-parse HEAD)" = "$UPSTREAM"
  git -C "$OPENAI_SOURCE_CACHE" diff --quiet HEAD
  cp -a "$OPENAI_SOURCE_CACHE/." "$ROOT/upstream/"
else
  git -C "$ROOT/upstream" init -q
  git -C "$ROOT/upstream" remote add origin https://github.com/openai/math.git
  git -C "$ROOT/upstream" fetch --depth=1 --filter=blob:none origin "$UPSTREAM"
  { printf '/LICENSE\n/lean/LICENSE\n'; for p in "${SRC[@]}"; do cat "$p/upstream-paths.txt"; done; } |
    sort -u | git -C "$ROOT/upstream" sparse-checkout set --no-cone --stdin
  git -C "$ROOT/upstream" checkout -q FETCH_HEAD
fi
test "$(git -C "$ROOT/upstream" rev-parse HEAD)" = "$UPSTREAM"
git -C "$ROOT/upstream" diff --quiet HEAD
for p in "${SRC[@]}"; do
  while IFS= read -r f; do test -f "$ROOT/upstream$f"; done < "$p/upstream-paths.txt"
done
cd "$ROOT/check"
ln -s ../upstream/lean/OAI OAI
cp "$HERE/"{lakefile.toml,lake-manifest.json,lean-toolchain} .
mkdir -p .lake
if [[ -n "${MATHLIB_PACKAGES_CACHE:-}" ]]; then
  # The same exact dependency revisions and their normal downloaded cache 
  # may be reused. No OpenAI or local theorem .olean is reused.
  ln -s "$(cd "$MATHLIB_PACKAGES_CACHE" && pwd)" .lake/packages
else
  lake exe cache get
fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB"
python3 - <<'PY'
import json, subprocess
from pathlib import Path
for p in json.loads(Path('lake-manifest.json').read_text())['packages']:
    src=Path('.lake/packages')/p['name']
    revision=subprocess.check_output(['git','-C',str(src),'rev-parse','HEAD'],text=True).strip()
    if revision!=p['rev']: raise SystemExit(f"Revision mismatch: {p['name']}")
    subprocess.run(['git','-C',str(src),'diff','--quiet','HEAD'],check=True)
print('All locked dependency source revisions verified.')
PY
mapfile -t TARGETS < <(for p in "${SRC[@]}"; do sed 's/^/+/' "$p/upstream-modules.txt"; done | sort -u)
lake build "${TARGETS[@]}" |& tee upstream-build.log
export LEAN_PATH="$PWD/.lake/build/lib/lean:$(for d in .lake/packages/*/.lake/build/lib/lean; do printf '%s/%s:' "$PWD" "$d"; done)"
mkdir -p .lake/build/lib/lean
for p in "${SRC[@]}"; do
  while read -r m; do
    [[ -n "$m" ]] || continue
    cp "$p/$m.lean" "$m.lean"
    lean -o ".lake/build/lib/lean/$m.olean" "$m.lean" |& tee "$m.verify.log"
  done < "$p/modules.txt"
done
python3 - <<'PY'
from pathlib import Path
import re
allowed={'propext','Classical.choice','Quot.sound'}
count=0
for p in Path('.').glob('*.verify.log'):
    t=p.read_text()
    for match in re.finditer(r'depends on axioms:\s*\[([^\]]*)\]',t,re.S):
        count+=1
        axioms={x.strip() for x in match.group(1).split(',') if x.strip()}
        if not axioms <= allowed: raise SystemExit(f'{p}: unexpected axioms {axioms-allowed}')
    if 'sorryAx' in t: raise SystemExit(f'{p}: sorryAx')
if count==0: raise SystemExit('No kernel axiom audits found')
print(f'Success: {count} kernel axiom audits use only the standard whitelist.')
PY
echo "Proof build succeeded in $ROOT/check"
