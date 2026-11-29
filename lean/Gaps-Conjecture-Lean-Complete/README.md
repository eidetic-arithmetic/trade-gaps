# The gaps conjecture for trades with repeated blocks

Lean 4.19.0 checks `Trades.gaps_conjecture : Trades.GapsConjecture`. For each strength t, the positive volumes below twice the minimum are exactly 2^(t+1) − 2^j for 0 ≤ j ≤ t. The theorem quantifies over all finite carrier sizes and all integer-valued block multiplicities. Its converse constructs a witness for every admissible exponent.

The checked theorem `Trades.classical_uniform_gaps` gives the same spectrum for uniform blocks of size k ≥ t using incidence tests of exactly t points. The carrier and k vary when forming the spectrum. The equivalence in the stated window is `Trades.classical_uniform_iff`.

## Reproduce the verification

Install the toolchain named in `lean-toolchain`, make its `lean` binary available on PATH, and run these commands in the extracted directory.

```sh
lean --version
sha256sum -c SHA256SUMS
bash verify.sh --require-full
```

With elan, the installation command is `elan toolchain install leanprover/lean4:v4.19.0`. A standalone release binary also works. Set `LEAN_BIN` to its absolute path if necessary. The script uses Bash, Python 3 and a fresh temporary directory for compiled modules. Once the toolchain is installed, the verification works offline. Both verifier modes compile the complete proof; `--require-full` makes the intended check explicit.

The actual output is in `logs/verify-require-full.log`. The exact target and its audit are:

```lean
#check (Trades.gaps_conjecture : Trades.GapsConjecture)
#print axioms Trades.gaps_conjecture
```

```text
Trades.gaps_conjecture : Trades.GapsConjecture
'Trades.gaps_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The script rejects any dependency outside that set. It repeats the audit for the uniform theorem, the low-weight geometry and the exceptional-case rigidity. The Python computations run after Lean verifies the proof and provide supplementary finite checks.

## Read or reuse the proof

Start with `Proof-Guide.pdf` or its source `PROOF.md`. The final four theorems are in `GapsComplete.lean`. The original conjecture and the existence construction are in `GapsWitness.lean`. The original definitions of signed trade, incidence, mass, volume and attainability have been compared byte for byte with Round 2; see `logs/statement-fidelity.log`.

`GapsGeometry.lean` states the sufficient binary geometric result. `GapsDescent.lean` finds a minimum flat meeting a low word in more than half that flat. `GapsToggle.lean` uses the decrease in weight. `GapsDenseStep.lean` and `GapsThreeFlats.lean` supply its two upward steps. The multiplicity split and affine compression then lead to the fourth-moment rigidity theorem. The resulting proof has no premise from the Kasami–Tokura classification. `GapsProgress.lean` retains the earlier conditional theorem as part of the development.

For a second check, the complete 4.19 proof is available as one source importing only Std. In an empty directory with only a copy of this file, run:

```sh
lean RepeatedBlockGaps.lean
```

Copy the file from `submission/RepeatedBlockGaps.lean`. The generator `python3 submission/make_standalone.py` reproduces it from the modular sources. The platform-version material and the proposed problem statement are described in `submission/Submission.md`. The full import graph and release checksums are in `DEPENDENCIES.md`.

## Provenance

`provenance/Gaps-Conjecture-Final.pdf` is Jason Gray's original mathematical manuscript. `provenance/Gaps-Original-Source-and-Certificates.zip` contains its sources and certificates. `provenance/Integral-Trades-Lean-and-Source.zip` is the earlier verified project; the root `paper.tex` belongs to that earlier project. The unmodified Round 2 handoff is preserved as `provenance/Gaps-Conjecture-Lean-Round2.zip`. The files named `BASELINE-*`, `FIRST-DRAFT-README.md`, `ROUND2-README.md` and the uppercase root log files preserve historical results. The completed build and its verification records are in `logs/`. The project contains source and audit records; compilation produces fresh object files locally.
