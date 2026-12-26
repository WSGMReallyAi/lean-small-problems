#!/usr/bin/env bash
# Run at any path in the checkout, or from the source-only review bundle.
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build LeanSmallProblems.CHSH.DetectorUniversal
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean scripts/chsh/Detector.lean > "$audit"
diff -u scripts/chsh/detector.txt "$audit"
grep -E 'depends on axioms|does not depend on any axioms' "$audit" |
  cut -d"'" -f3 | sort | uniq -c
for source in LeanSmallProblems/CHSH/SharedElimination.lean LeanSmallProblems/CHSH/Detector*.lean; do
  leaf=$(basename "$source" .lean)
  lake env leanchecker -v "LeanSmallProblems.CHSH.$leaf"
done
