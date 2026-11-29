# Gaps conjecture for trades with repeated blocks — Lean formalization draft

**Status: INCOMPLETE AND NOT KERNEL-VERIFIED.** The original theorem is a mathematical result in `Gaps-Conjecture-Final.pdf`. This archive is a new formalization attempt, not a successful Lean certification or a submission to Left to Solve.

The current execution environment contains no Lean compiler. The attempt to obtain Lean 4.19.0 from the official GitHub release failed because network name resolution was unavailable. The new build exited 127; see `NEW-LEAN-ATTEMPT.log`. New Lean files have undergone source inspection only; elaboration and tactic errors may remain. The recovered project, by contrast, includes a prior successful Lean 4.19.0 log for its own theorems. That old log is preserved as `BASELINE-verification.log` and is not evidence for any new declaration. The exact original archive is also supplied in `provenance/`.

## Target and conventions

The exact target is `Trades.GapsConjecture` in `GapsWitness.lean`:

```lean
def Attainable (t : Nat) (m : Int) : Prop := ∃ (n : Nat) (f : Pt n → Int),
    Trade n (t+1) f ∧ 0 < mass n f ∧ mass n f < 2*(2:Int)^(t+1) ∧ volume n f=m

def GapsConjecture : Prop := ∀ (t : Nat) (m : Int), Attainable t m ↔
  ∃ j : Nat, j≤t ∧ m=(2:Int)^(t+1)-(2:Int)^j
```

`Pt n` is the n-bit cube. The table `f` is integer-valued, not Boolean and not restricted to ±1. Its positive and negative entries are the two disjoint multisets of blocks, with unrestricted multiplicities. `Trade n h` tests every incidence moment of order strictly below h. The empty moment forces the signed sum to be zero, so `mass = 2*volume`. The dimension n is universally quantified in the exclusion direction and existentially quantified in the realization direction. There is no fixed carrier-size cap. The displayed theorem is the signed-table form of Theorem 1.1 of the original manuscript. The separate uniform-block equivalence for classical t-trades has not been formalized here; see Section 6 of the original paper for its mathematical proof.

## Why this route

Section 42 of the later manuscript *Fourier Norm Spectra and the Arithmetic of Combinatorial Trades* (Anchor-Free Revision, November 2026) supplies a shorter route to the exclusion: work in the stronger model where every Walsh coefficient is divisible by 2^h, without requiring the ordinary real moments to vanish. The odd support satisfies the binary Reed–Muller parity tests. Use the low-weight normal forms of Kasami and Tokura. If the odd support is a flat or the symmetric difference of two flats, it has a parity-equivalent signed unit-table representative b with the same Walsh divisor. Replace f by the two layers (f+b)/2 and (f-b)/2. These preserve mass, preserve Walsh divisibility and halve the maximum absolute entry (rounding up). Iterate until the table is a signed unit table, or the exceptional quadratic normal form occurs. The quadratic case forces normalized mass 15/8. This route avoids the lengthy large-rank gluing and small-rank case split of the original proof. It depends on the later manuscript's Lemmas 42.2 and 42.3, not on an assumed conclusion of the original conjecture.

## New Lean source map

* `GapsCore.lean`: mass and volume, minimum mass, Walsh trichotomy, odd support, a two-test proof of the first forbidden interval, the exclusion for t≤2 at every carrier size, and the exact all-strength exclusion target.
* `GapsSplitting.lean`: arithmetic of the two layers, mass preservation, preservation of Walsh divisibility and odd support, strict reduction of multiplicities above one, and the conditional all-dimension reduction by induction on the maximum coefficient bound.
* `GapsBinary.lean`: mod-two incidence tests obtained from Walsh divisibility, explicit injective affine embeddings, Walsh divisibility of flat indicators, parity representatives in the first two normal forms, precise hypotheses K and Q, and the implication from K and Q to the splitting inputs.
* `GapsWitness.lean`: uniform family of two parity cubes meeting at a single origin, extended by j common free bits. This supplies the intended proof of all admissible volumes with no upper bound on t. Exact biconditional target and conditional assembly.
* `GapsReduction.lean`: final **conditional** theorem `Trades.gaps_conjecture_of_KQ`, full signatures and axiom audits. It is not the theorem `Trades.gaps_conjecture`.

All new modules are drafts. No admitted lemmas or nonstandard axiom declarations were inserted. The two remaining mathematical inputs are **explicit parameters**. Checking a conditional theorem with standard axiom dependencies would not discharge those parameters.

## Remaining formal work

**K: `Trades.KasamiTokuraInput`.** Prove the classical low-weight theorem in the binary parity-moment model. The needed statement is explicit: nonzero 0/1 table, parity incidence tests through h−1, weight < 2·2^h, known weight spectrum, and the three affine normal forms. The definitions of `AffineEmbedding`, `flatIndicator`, `BinaryCode`, `QuadraticType` and `SixNondegenerate` are already present. The classical theorem is not itself proved in the original manuscript and has not been located in the recovered Lean code. It must be proved in Lean or imported from an independently checked library theorem with matching hypotheses. It cannot be introduced as an axiom. See Kasami–Tokura (1970), DOI 10.1109/TIT.1970.1054545, and Ghorbani–Kamali–Khosrovshahi–Krotov (2020), DOI 10.37236/8367, Lemma 13.

**Q: `Trades.QuadraticRigidityInput`.** Prove the exceptional case of the stronger Walsh-divisible model. This is the genuinely new remaining analytic step in the chosen proof route (Lemma 42.3 of the later manuscript). The following is the proof dependency plan; it is not a formal proof:

1. Use the hyperplane restriction formula: twice the transform of a slice is the sum or difference of the two original Walsh coefficients. Thus a nonempty slice outside the containing (h+2)-flat has mass at least D/2. The odd support already contributes at least 7D/4, ruling out such a slice under L<2D. Transfer the table to that affine flat.
2. Normalize its Walsh coefficients to F in {−1,0,1}; inversion gives z = W(F)/4. Choose a six-dimensional subspace X on which the polar form of the odd-support quadratic is nonsingular, and a complement Y. The parity support on every X-fiber has 28 or 36 points: square the quadratic sign sum and use nontrivial-character orthogonality.
3. For each character v on X define g_v(y) as the signed X-fiber Walsh sum divided by 16, and M_y as its mass divided by 16. By the full inversion formula g_v(y) is an integer signed sum of F(v,η), has constant parity over y, and |g_v(y)|≤M_y. Six-dimensional Parseval gives sum_x z(x,y)^2 = 4 sum_v g_v(y)^2. The latter inner sum is even since sum_v g_v(y) is divisible by four. The fiber mass is even. Mass 28 is incompatible with square sum divisible by eight, so every fiber mass is ≥30. Since average M_y<2, there is a fiber of mass 30. It must have 28 odd entries and one double entry, not a triple; its square sum is 32. There are exactly eight odd g_v on it, all ±1. Hence on every fiber the square sum is divisible by sixteen. Mass 32 would force one of the square sums 36, 40, 44, 52, none of which is divisible by sixteen.
4. On the eight odd g_v indices C, use M_y ≥ 15/8+(|g_v(y)|−1)/2. It follows that the spectral norm of F(v,·) is <5/4. The binary first gap (adapt the existing two-test proof to Walsh divisibility alone, including the signed-flat equality case) makes this norm one. Since g_v is odd, F(v,·) is supported on one frequency. Off C use M_y ≥15/8+|g_v(y)|/8; the spectral norm of F(v,·) is <1, so it is zero.
5. The eight points C have affine rank six by nonsingularity of the quadratic parity support, and their vector sum is zero by integrality of the four-scaled inverse. They have one affine relation, involving all eight. The eight lifted points have affine rank six or seven. With an independent global sign, their character values are either eight independent signs or eight signs with one prescribed product. The three possible first absolute moments are 35/16, 15/8, 5/2. Only 15/8 is below two. This is a small binomial computation suitable for a kernel `decide` certificate.

Completing K and Q, elaborating the rest of the draft, and auditing an unconditional theorem are necessary for a genuine Lean proof. Do not mistake `gaps_conjecture_of_KQ` or a finite computation for that proof.

## Build and audit

Install Lean 4.19.0 (the existing Std-only project's pinned release). Run:

```bash
bash verify.sh
```

The script rebuilds the baseline, attempts all new draft modules, checks the printed axiom dependencies against the allowlist (`propext`, `Classical.choice`, `Quot.sound`), and executes finite checks. The baseline uses no mathlib. If extending the new modules with mathlib, the toolchain and package manifest must be explicitly updated. The original checked code should remain unchanged unless a portability fix is required.

When K and Q are proved, add `GapsComplete.lean` importing `GapsReduction`, with an unconditional declaration `Trades.gaps_conjecture : Trades.GapsConjecture`. Then run:

```bash
bash verify.sh --require-full
```

This option requires the actual unconditional theorem and audits it. It is deliberately not satisfied by the current archive. A successful type check still calls for reviewing that the Lean statement captures the historical conjecture without altered definitions, hidden assumptions, or inadmissible dependencies.

## Evidence actually obtained in this turn

* `PAPER-CHECK-THIS-RUN.log`: reran the manuscript's cut-polynomial tables, extremizer computations, quadratic profiles, direct incidence audits, convolutions and direct products against their recorded results. All passed. Did not rerun the full connected-graph enumeration or its independent C++ implementation.
* `BASELINE-PYTHON-THIS-RUN.log`: reran the recovered Lean project's separate Python checks; passed.
* `NEW-ARITHMETIC-CHECK.log`: independent tests of the new split arithmetic (385 scalar cases) and two-cube construction (36 strengths/deficits through t=7); passed.
* `NEW-LEAN-ATTEMPT.log`: no Lean installation, exit 127. No new kernel proof or compiler output claimed.

The PDF, its attached source/certificates, the exact recovered archive and the new draft remain separate in `provenance/`.
