#!/usr/bin/env bash
# Reproduce the four groups of previously formalized statements.
# The new general projection argument and resource bound are paper proofs.
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build LeanSmallProblems.CHSH.All
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
for group in Centered Gap Incidence Trip; do
  spec="scripts/chsh/$group.lean"
  out="scripts/chsh/${group,,}.txt"
  lake env lean "$spec" >"$audit"
  diff -u "$out" "$audit"
  echo "$group"
  grep -E 'depends on axioms|does not depend on any axioms' "$audit" |
    cut -d"'" -f3 | sort | uniq -c
done
# Pass individual module names to bound peak memory.
sed -n 's/^import //p' scripts/chsh/{Centered,Gap,Incidence,Trip}.lean |
  lake env xargs -P "${JOBS:-1}" -n 1 leanchecker -v
