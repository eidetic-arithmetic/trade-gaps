# The gaps conjecture for trades with repeated blocks

**Prepared by Jason Gray (jasongray1649), with Codex.** This packet requests review of the mathematical statement and a proof already in hand. The mathematical manuscript, its certificates and the checked formalization accompany it. Historical priority and venue acceptance are separate review questions.

## Proposed problem

For every nonnegative integer t, let V range over finite sets. Give each subset X of V an arbitrary integer multiplicity f(X). A positive coefficient counts copies in the positive leg and a negative coefficient counts copies in the negative leg. For every subset S of size at most t, require that the signed sum over all X containing S vanishes. The empty test makes the total multiplicities in the two legs equal. Let m be their common value.

Determine all positive attainable volumes m strictly below 2^(t+1). The asserted spectrum consists exactly of the integers 2^(t+1) − 2^j with 0 ≤ j ≤ t. This includes an existence assertion for each j. In the equivalent uniform-block formulation the carrier and the common block size may vary, and the incidence tests can be taken on exactly t points.

## Historical sources and mathematical content

Ghorbani, Kamali, Khosrovshahi and Krotov attribute the conjecture to work by Khosrovshahi and Malik and, independently, by Mahmoodian and Soltankhah. Their references include theses from 1988 and papers from 1990 and 1992. Page 2 distinguishes Krotov's simple-trade theorem from the repeated-block question then open; Section 2.1, equations (1) and (2), identifies the signed integer model with the multiset definition. [2020 paper](https://doi.org/10.37236/8367) · [2018 simple-trade theorem](https://doi.org/10.1002/jcd.21592)

The accompanying Lean proof derives the binary low-weight geometry used in the multiplicity argument. It finds a minimum affine flat whose symmetric difference with the binary word reduces its weight. An induction on weight gives one flat, a symmetric difference of two flats, or a dense word contained in an affine flat of dimension t+3. The dense odd-support case for signed tables has a single absolute mass, 15·2^(t+1)/8, by Parseval and a fourth-moment calculation. Signed parity cubes realize every permitted volume.

## Files for review

`ProblemStatement.lean` gives the proposed proposition `OMA.S_gaps_conjecture_trades_with_repeated_blocks.Problem`, using only Std. It defines points, summation, incidence, order and one-leg volume directly. The statement puts the strict window directly on the volume and tests subsets of size at most t.

`proofs/gaps-conjecture-trades-with-repeated-blocks.lean` is a single candidate proof in the platform's expected namespace and format. The included metadata under `content/proposals/` discloses the manuscript and complete formalization. Its historical reference field describes the open status documented in 2020.

`RepeatedBlockGaps.lean` is the standalone 4.19.0 proof, including axiom reports. `lean-4.33.1/RepeatedBlockGaps.lean` is a separately checked standalone port to the platform's pinned toolchain. Both expose the original target and the classical uniform theorem, and both import only Std.

## Verification and intake status

The proposed problem has no matching official identifier in the catalogue searches made during preparation. The slug is proposed here. The current platform requires a registered statement as the first import of each submission, and reserves its ordinary new-problem vote for open problems. This packet discloses that a proof exists and asks the maintainers how they wish to register and review it. No public submission or acceptance is claimed. [Proof intake](https://lefttosolve.com/join) · [Problem intake](https://lefttosolve.com/propose)

The platform's unmodified proposal validator passed the JSON against the downloaded catalogue. Its proof linter passed the proposed file in a local staging directory containing the proposed identifier and statement. The staged output is in `../logs/submission-staged-lint.json`. The linter's catalogue-status field reflects that local scenario. The official Actions checker has not run.

To replay the candidate independently, use Lean 4.33.1 and run:

```sh
python3 submission/check_intake.py
```

Run from the project root. The first pass imports only the proposed definitions and proves their proposition outright. The script uses that checked declaration to provide the proposed catalogue module locally, then compiles the actual submission file unchanged and checks `OMA.solution` against the independently declared proposition. Both passes are audited. The complete transcript is `../logs/submission-4.33.1.log`. The local two-pass arrangement keeps the package free of statement stubs and mathematical axioms.

For a direct kernel replay on the 4.33.1 standalone, copy its file into an empty directory and run the following with that release on PATH:

```sh
lean -o RepeatedBlockGaps.olean RepeatedBlockGaps.lean
LEAN_PATH="$PWD" leanchecker -v --fresh RepeatedBlockGaps
```

The recorded replay imported the standard-library closure and checked every declaration in a fresh environment. The verification output is in `../logs/leanchecker-fresh-4.33.1.log`.
