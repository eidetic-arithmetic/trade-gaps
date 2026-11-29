# Beyond the gaps in the volumes of integral trades

Private research manuscript by Jason Gray, November 2026. This archive contains the TeX manuscript, Lean 4 proofs, independent exact Python checks and the verification output. Nothing in it requires mathlib or a third-party Lean package.

## Reproduce

With Lean 4.19.0 on PATH and Python 3 installed, run `bash verify.sh` from the extracted directory. The script builds the modules in dependency order in a new temporary directory, prints the axioms of the main declarations, and runs the Python cross-check. With a standalone Lean installation set LEAN_BIN to the absolute path to lean. For an elan installation, the included lean-toolchain file selects the release. To build the article run `latexmk -pdf paper.tex` with a standard TeX Live installation.

## Theorem map

* Cube and Separation define integer-valued functions on the Boolean cube, signed inclusion moments, unnormalized Walsh coefficients and mass. They prove Fourier divisibility, a hyperplane mass floor and the two-test separation inequality.
* NormalForm and Realization establish both directions of the signed linear-form representation in cube dimension t+2.
* Moments, Classification, Binomial and SecondBand reduce the first absolute moment to a finite list of weight patterns and establish both exclusions for unbounded t. Binomial proves the Pascal recurrence used for fast, exact evaluation.
* Examples and Witnesses verify all eleven rows at their first possible cube dimension, the strict half-support inequality, the parity lift and the sharp family for all positive integer coefficient levels. Witnesses uses a constant unit weight even in the row where Examples uses a constant of two. The absolute signed-sum distribution agrees.
* Coordinate and Projection verify preservation of strength by coordinate selection, the mass identity under injection on support, contraction under any discrete marginal, Fourier inversion and the identity for testing a pushforward.
* FourTests and Window prove the four-sign inequality, sign compatibility on a plane, the four-dimensional section obstruction and sharpness of the local constant.
* Audit prints the actual axiom dependencies. The proof development uses no admitted lemmas or native decision procedure. The independent Python computation evaluates every one of the 4,096 local sign patterns.

In the code, `Trade n h f` means that inclusion sums vanish through order h-1. At n=t+2, the normalized volume is 2*mass/2^n. The upper-band table stores (unit count, double count, numerator, denominator). The four-dimensional theorem is stated for the Fourier transform of a four-bit marginal. The paper identifies that transform with the section of frequencies via the four coordinate tests. The all-rank volume spectrum above twice the minimum remains open in this work.
