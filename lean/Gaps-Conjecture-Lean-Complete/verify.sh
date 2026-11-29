#!/usr/bin/env bash
# Verify the complete project using only the pinned Lean distribution.
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="${LEAN_BIN:-lean}"
if ! command -v "$lean_bin" >/dev/null 2>&1; then
  echo "Lean is required. Install the release specified in lean-toolchain (4.19.0)." >&2
  exit 127
fi
"$lean_bin" --version
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
modules=(Cube Separation NormalForm Moments Classification FourTests Examples Projection Coordinate Binomial SecondBand Realization Witnesses Window GapsCore GapsSplitting GapsBinary GapsWitness GapsMoments GapsQuadratic GapsAffine GapsReedMuller)
for module in "${modules[@]}"; do
  echo "Checking $module"
  "$lean_bin" -o "$build/$module.olean" "$module.lean"
done
"$lean_bin" Audit.lean | tee "$build/baseline-audit.txt"
"$lean_bin" -o "$build/GapsReduction.olean" GapsReduction.lean | tee "$build/draft-audit.txt"
"$lean_bin" -o "$build/GapsProgress.olean" GapsProgress.lean | tee "$build/progress-audit.txt"
python3 audit_axioms.py "$build/baseline-audit.txt" "$build/draft-audit.txt" "$build/progress-audit.txt"
case "${1:-}" in
  ""|--require-full) ;;
  *) echo "Usage: bash verify.sh [--require-full]" >&2; exit 2 ;;
esac
complete=(GapsUniform GapsGeometry GapsBinaryMinimum GapsBinaryGap GapsFiber
  GapsDescent GapsToggle GapsFlatRestriction GapsDenseStep GapsFlatSets
  GapsFlatJoin GapsFlatTranslate GapsTriple GapsTripleQuarter GapsThreeFlats GapsClassical GapsComplete)
for module in "${complete[@]}"; do
  echo "Checking $module"
  "$lean_bin" -o "$build/$module.olean" "$module.lean"
done
cat > "$build/FullAudit.lean" <<'LEAN'
import GapsComplete
#check (Trades.gaps_conjecture : Trades.GapsConjecture)
#print axioms Trades.gaps_conjecture
LEAN
"$lean_bin" "$build/FullAudit.lean" | tee "$build/full-audit.txt"
python3 audit_axioms.py "$build/full-audit.txt" --require-one
"$lean_bin" AuditComplete.lean | tee "$build/geometry-audit.txt"
python3 audit_axioms.py "$build/geometry-audit.txt"
echo 'Unconditional repeated-block gaps conjecture verified.'
python3 audit_compute.py
python3 check_gaps_arithmetic.py

python3 check_quadratic_moments.py
