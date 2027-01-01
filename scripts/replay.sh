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
for f in \
  FiniteGroupBirthday/Latin/MainTheorem.lean \
  FiniteGroupBirthday/Latin/Stronger/ExtremeMain.lean \
  FiniteGroupBirthday/Latin/Stronger/FiniteBinsMain.lean \
  FiniteGroupBirthday/Latin/Stronger/RealInterior.lean \
  FiniteGroupBirthday/Latin/Stronger/ExtremeTransport.lean \
  FiniteGroupBirthday/Latin/Stronger/FiniteBinsTransport.lean \
  FiniteGroupBirthday/Latin/Stronger/FiniteBinsProbability.lean \
  FiniteGroupBirthday/Latin/Stronger/FiniteBinsTV.lean; do
  lake env lean --trust=0 "$f" | tee -a "$audit"
done
python3 - "$audit" <<'PY'
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
names = {
    "FiniteGroupBirthday.Latin.uniformOccupancy",
    "FiniteGroupBirthday.Latin.rawUniformOccupancy",
    "FiniteGroupBirthday.Latin.uniformRangeL2",
    "FiniteGroupBirthday.Latin.finiteGroupRangeL2",
    "FiniteGroupBirthday.Latin.Stronger.maximumLoad_attained",
    "FiniteGroupBirthday.Latin.Stronger.extremeClaim",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBins.empirical_product_poisson",
    "FiniteGroupBirthday.Latin.Stronger.RealInterior.uniform_cut_moment",
    "FiniteGroupBirthday.Latin.Stronger.RealInterior.atom_on_paths",
    "FiniteGroupBirthday.Latin.Stronger.RealInterior.fixedSiteAtom_real",
    "FiniteGroupBirthday.Latin.Stronger.ExtremeTransport.maximum_encode",
    "FiniteGroupBirthday.Latin.Stronger.ExtremeTransport.maximum_group",
    "FiniteGroupBirthday.Latin.Stronger.ExtremeTransport.labeled_extreme",
    "FiniteGroupBirthday.Latin.Stronger.ExtremeTransport.group_extreme",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBinsTransport.visits_path_eq",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBinsTransport.labeled_error_encode",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBinsTransport.group_error_encode",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBinsTransport.labeled_bins",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBinsTransport.group_bins",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBins.cell_hasSum",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBins.productMass_hasSum",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBins.binTV_greatest",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBins.binTV_eq_eventSup",
    "FiniteGroupBirthday.Latin.Stronger.FiniteBins.empirical_eventSup_product_poisson",
}
allowed = {"propext","Classical.choice","Quot.sound"}
reported = {}
def record(name, axioms):
    if name in reported:
        raise SystemExit(f"Duplicate axiom report: {name}")
    reported[name] = axioms
for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
    record(name, {x.strip() for x in values.split(",") if x.strip()})
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    record(name, set())
if set(reported) != names or any(not x <= allowed for x in reported.values()):
    raise SystemExit(f"Unexpected axiom audit: {reported}")
print("All 24 declarations verified (17 principal, 7 supporting); only standard axioms.")
PY
