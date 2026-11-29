#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="${LEAN_BIN:-lean}"
"$lean_bin" --version
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
modules=(Cube Separation NormalForm Moments Classification FourTests Examples Projection Coordinate Binomial SecondBand Realization Witnesses Window)
for module in "${modules[@]}"; do
  echo "Checking $module"
  "$lean_bin" -o "$build/$module.olean" "$module.lean"
done
"$lean_bin" Audit.lean | tee "$build/axioms.txt"
if grep -Eq 'sorryAx|ofReduceBool|ofReduceNat' "$build/axioms.txt"; then
  echo "Unexpected axiom in report" >&2
  exit 1
fi
python3 audit_compute.py
