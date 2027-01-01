#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
while read -r sha path; do
  [[ "$sha" == \#* || -z "$sha" ]] && continue
  [[ "$(git hash-object "$path")" == "$sha" ]] || { echo "Source mismatch: $path" >&2; exit 1; }
done < SOURCE-BLOBS.txt
if grep -REn '\b(sorry|admit|axiom|sorryAx)\b' FiniteGroupBirthday.lean FiniteGroupBirthday/; then
  exit 1
fi
lake build
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
for f in FiniteGroupBirthday/Latin/MainTheorem.lean FiniteGroupBirthday/Latin/Stronger/ExtremeMain.lean FiniteGroupBirthday/Latin/Stronger/FiniteBinsMain.lean; do
  lake env lean --trust=0 "$f" | tee -a "$audit"
done
python3 - "$audit" <<'PY'
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
names = {"uniformOccupancy","rawUniformOccupancy","uniformRangeL2","finiteGroupRangeL2","maximumLoad_attained","extremeClaim","empirical_product_poisson"}
allowed = {"propext","Classical.choice","Quot.sound"}
reported = {}
for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
    reported[name.rsplit(".", 1)[-1]] = {x.strip() for x in values.split(",") if x.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    reported[name.rsplit(".", 1)[-1]] = set()
if set(reported) != names or any(not x <= allowed for x in reported.values()):
    raise SystemExit(f"Unexpected axiom audit: {reported}")
print("Seven declarations verified; only standard axioms.")
PY
