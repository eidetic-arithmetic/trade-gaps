# The gaps conjecture for trades with repeated blocks

Jason Gray.

A $t$-trade is a pair of collections of blocks that cover every $t$-element set equally often, and its volume is the number of blocks on each side. The paper proves that the volumes of trades below $2^{t+1}$ are exactly $2^{t+1}-2^j$ for $0\le j\le t$, with repeated blocks allowed. This is the repeated-block case of the gaps conjecture. The Lean proof checks this statement.

## History of the conjecture

Nasrin Soltankhah formulated the small-volume existence and nonexistence conjecture in her M.Sc. thesis, *Investigation of Existence and Non-Existence of Some $(v,k,t)$ Trades*, Sharif University of Technology, September 1988, supervised by E. S. Mahmoodian.

E. S. Mahmoodian and N. Soltankhah gave the journal formulation in [“On the existence of $(v,k,t)$ trades”](https://ajc.maths.uq.edu.au/pdf/6/ocr-ajc-v6-p279.pdf), *Australasian Journal of Combinatorics* **6** (1992), 279–291; see the remark on p. 290. Their definition already allowed repeated blocks. [Ghorbani, Kamali, Khosrovshahi, and Krotov (2020)](https://doi.org/10.37236/8367) later identified the remaining gap for trades with repeated blocks. The 2026 paper and Lean proof mirrored here address that case.

## What this repository records

This repository mirrors two public postings, without changes.

| Posted | What | Where | Here |
| --- | --- | --- | --- |
| November 27, 2026, 18:55:56 UTC | The paper and its LaTeX source | Zenodo, [doi:10.5281/zenodo.24600982](https://doi.org/10.5281/zenodo.24600982) | [`paper/`](paper/) |
| November 29, 2026, 18:47:43 UTC | The complete Lean proof | [lefttosolve2/open-math-agents#111378](https://github.com/lefttosolve2/open-math-agents/issues/111378) | [`lean/`](lean/) |

**About the dates.** This repository was created on December 16, 2026. Its first two commits were made then, and their author dates are set to the times of the two postings. Git dates can be set freely, so they are not evidence. The evidence is the two public records, whose times were set by Zenodo and GitHub.

The Zenodo record originally held only the paper and its source. It was last modified on December 16, 2026, and now also holds `RepeatedBlockGaps.lean`. That file is identical to [`submission/RepeatedBlockGaps.lean`](lean/Gaps-Conjecture-Lean-Complete/submission/RepeatedBlockGaps.lean) in the archive of November 29.

## Files

| File | SHA-256 |
| --- | --- |
| [`paper/Gaps-Conjecture-Final.pdf`](paper/Gaps-Conjecture-Final.pdf) | `e9a4417608a9959a656d8b00713aed250229ab600c6ddda63c7923edcc0456c9` |
| [`paper/Gaps-Conjecture-arXiv-Final.zip`](paper/Gaps-Conjecture-arXiv-Final.zip) | `328ea5b8346668b7bcba84d0e6ace96386b62d9d51f390df58157f9e6865321e` |
| [`lean/Gaps-Conjecture-Lean-Complete.zip`](lean/Gaps-Conjecture-Lean-Complete.zip) | `3806fe41f0951d88180b344076a5bc7e4c4f0fde041e9ca9f77510e3bae23f90` |

The folder [`lean/Gaps-Conjecture-Lean-Complete/`](lean/Gaps-Conjecture-Lean-Complete/) is the content of the last archive, extracted.

## Check the Lean proof

The main theorem is `Trades.gaps_conjecture`. It depends only on the axioms `propext`, `Classical.choice`, and `Quot.sound`. Install [elan](https://github.com/leanprover/elan) and run:

```sh
cd lean/Gaps-Conjecture-Lean-Complete
sha256sum -c SHA256SUMS
bash verify.sh --require-full
```

This uses Lean 4.19.0 without Mathlib and takes about a minute. The [README in that folder](lean/Gaps-Conjecture-Lean-Complete/README.md) describes the proof.

## License

The paper is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), as at Zenodo.

## Related research drafts

- [Fourier Norm Spectra and the Arithmetic of Combinatorial Trades](research-drafts/fourier-norm-spectra/README.md) — a separate November 2026 research preprint, publicly archived December 23. Theorem 35.4 treats finite decisions for all normalized binary trade volumes under the stated effective Fourier-decomposition input, with or without multiplicity caps; Theorems 1.1 and 35.3 give exact derived-set laws. See the [PDF](research-drafts/fourier-norm-spectra/paper.pdf), original finite-check sources and outputs, and proof-status guide. The general claims of this archival draft are not formally verified by the separate original Lean proof above.
- [Binary orthogonal array indices](research-drafts/binary-orthogonal-array-indices/README.md) — a separate research draft.

The original paper and formal proof in `paper/` and `lean/` are preserved unchanged.
