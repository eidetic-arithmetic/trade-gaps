# Gaps conjecture — second formalization attempt

**Status: mathematical proof of the exceptional case supplied; new Lean source NOT kernel-checked. The unconditional theorem is not yet established in Lean.** The original signed-table theorem remains `Trades.GapsConjecture` (GapsWitness.lean); its definition is unchanged. The new proposed declaration is `Trades.gaps_conjecture_of_K : Trades.KasamiTokuraInput → Trades.GapsConjecture` (GapsProgress.lean). It has one explicit classical mathematical premise. No new axiom or admitted proof was inserted. The Lean source has not been compiled, and tactic/elaboration errors may remain.

## New mathematical simplification: discharge the exceptional quadratic case

The earlier draft used the later Fourier-norm paper's six-dimensional slicing argument. Instead we prove a stronger local lemma by second and fourth moments. No quadratic polar form is needed. Let z be an integer table on a cube of dimension h+2, D=2^h, L=sum|z|<2D, U=sum(z mod 2)≥7D/4. Suppose all Walsh coefficients of z are divisible by D. Write F=Wz/D, which takes values in {-1,0,1}, and K=sum|F|. Inversion gives WF=4z. Write S=sum z². Then 4S=DK by Parseval, and 4|z(x)|≤K everywhere.

For v=|z(x)|, the pointwise inequality 4v²≤(K+4)v−K(v mod 2) holds. For even v use 4v≤K; for odd v multiply 4v≤K by v−1. Summing gives DK≤(K+4)L−KU. With L<2D and U≥7D/4 this implies 3K≤32, hence K≤10 and |z|≤2. Therefore S=2L−U. Since 4S=DK, L<2D and U≥7D/4 give K<9. K is even because sum F=4z(0) and sum|F|≡sum F (mod 2). Also S≥L≥U yields K≥7. Hence K=8 and S=2D.

Some cell has |z|=2, since otherwise S=L<2D. At that cell the triangle inequality for WF=4z saturates. Thus a global sign and character twist convert F to the binary indicator b=|F| of eight frequencies. Those operations do not change the distribution of the absolute Walsh values. Let c=b*b be convolution on the binary group. Then sum c=64, c(0)=8, and every nonzero c(a) for a≠0 is at least two (each ordered pair is paired with its reverse). Consequently sum c²≥64+2(64−8)=176. Since Wc=(Wb)², Parseval implies

    256 sum z^4 = sum (WF)^4 = sum (Wb)^4 ≥ 4D·176.

For |z|≤2, z^4=7z²−6|z|, so sum z^4=14D−6L. The preceding bound gives 8L≤15D. The reverse inequality follows from U=2L−2D and U≥7D/4. Thus L=15D/8.

To obtain the full Q input, first show that the support lies in the containing (h+2)-flat: a nonzero outside point belongs to an affine hyperplane disjoint from the flat, whose slice mass is at least D/2 by the half-sum Walsh formula. Added to U≥7D/4 this contradicts L<2D. Transport the table to the flat without changing its mass, odd-support count or Walsh divisor. Character extension and separation are proved using Walsh inversion of the push-forward of a character and of the flat indicator, respectively. This establishes the mathematical statement of `QuadraticRigidityInput` without invoking the Kasami–Tokura theorem.

## New modules

* `GapsMoments.lean`: recursive finite-sum identities, character-group identities, Parseval, convolution, and the 176 lower bound for eight frequencies.
* `GapsQuadratic.lean`: peak normalization, multiplicity bound, saturation and fourth-moment argument; intended proof of `dense_odd_rigidity_local`.
* `GapsAffine.lean`: character extension/separation, hyperplane mass floor, support compression, and intended proof `quadratic_rigidity_by_moments : QuadraticRigidityInput`.
* `GapsReedMuller.lean`: minimum-weight inequality by recursion on cube dimension, complement-incidence/submask transform correspondence, and mod-two involution of the subset transform. These supply preliminary facts needed for K, but not the low-weight classification.
* `GapsProgress.lean`: assembles the previous reduction and the new Q proof; explicitly conditional on K, with axiom audit and signature check.

The previous README is preserved as `FIRST-DRAFT-README.md`, and the baseline provenance and previous logs are retained. Its description of Q as missing reflects the previous attempt, not the new mathematical argument. All new Lean modules require actual elaboration; the previous successful baseline verification log covers only the original modules, not these or the first draft's additions.

## Remaining work

Prove `KasamiTokuraInput` in GapsBinary.lean (classical low-weight normal forms and their weights), or import a matching independently checked theorem. The new Reed–Muller lemmas establish the degree bridge and minimum bound but not the affine normal forms. This is a substantial theorem from 1970, not a routine arithmetic check. Citation: Kasami and Tokura, *On the weight structure of Reed–Muller codes*, IEEE Trans. Inf. Theory 16 (1970), 752–759, DOI 10.1109/TIT.1970.1054545. Then elaborate and repair all new files, establish the unconditional `Trades.gaps_conjecture : Trades.GapsConjecture`, and audit it with `#print axioms`. Do not use an assumed classification or a conditional theorem as a submission to Left to Solve. The separate classical uniform-block equivalence has not been formalized.

## Checks and reproduction

`python3 check_quadratic_moments.py` ran successfully. It checks 8,101 scalar inequalities, all 22 basis-normalized eight-point configurations with XOR zero (not 22 distinct equivalence classes; the normalization can duplicate orbits), all 12,870 eight-element subsets of F2^4, and all 256 three-bit Boolean tables for the subset-inversion identity. Exactly one of the 22 normalized configurations satisfies the dense subthreshold conditions, with ratio 15/8. The fourth-moment proof itself is dimension-free and does not depend on any of these finite computations. See `QUADRATIC-MOMENTS-CHECK.log`.

`bash verify.sh` again failed immediately because Lean 4.19.0 is not installed (exit 127). Official release download was attempted; DNS failed. No new kernel audit succeeded. See `NEW-LEAN-ATTEMPT-ROUND2.log`. With Lean 4.19.0 installed, `bash verify.sh` is the intended command for elaborating all modules and auditing their dependencies. `bash verify.sh --require-full` additionally requires `GapsComplete.lean` and an actual unconditional theorem of exactly the original target type; it cannot pass as supplied. The test script is deliberately fail-closed for the missing full proof.
