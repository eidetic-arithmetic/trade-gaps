# Fourier Norm Spectra and the Arithmetic of Combinatorial Trades

Jason Gray, November 2026. Mathematical investigation, proofs, computations, and manuscript preparation by Astra (OpenAI) at his direction, as credited in the original manuscript.

**Research draft — public archival edition, 23 December 2026.** These are written research proofs and finite computational illustrations, not a referee report or a Lean-verified theorem package. This release preserves the complete November manuscript in its original edition, not an extracted or newly peer-reviewed article.

[Read the original PDF](paper.pdf) · [LaTeX source](paper.tex) · [Original build and check instructions](ORIGINAL-README.md) · [Proof and verification guide](VERIFICATION.md) · [Exact source manifest](SOURCE-BLOBS.tsv) · [SHA-256 manifest](SHA256SUMS)

## Start with the all-strength decision theorem

Theorem 35.4 concerns normalized volumes of **binary integral trades**, with arbitrary ground-set size and strength. Let the signed table be $z:\mathbb F_2^v\to\mathbb Z$, let $h=t+1$, and require its Walsh transform to vanish on every frequency of Hamming weight less than $h$. A nonzero table has normalized volume $x=\lVert z\rVert_1/2^h$. A cap $B\ge1$ requires $|z(u)|\le B$ at every point; the simple case is $B=1$. The theorem addresses this binary signed-table model, not all fixed-block-size or nonbinary trade models.

The manuscript proves that for a nonnegative dyadic target $x$, with or without a prescribed positive integer multiplicity cap, spectrum membership is decidable by finite enumeration. If $x\le M$ and $2^b x$ is integral, the strength and number of coordinates of a realizing witness are bounded in terms of $M,b$ alone, independently of the cap. The proof gives effective bounds relative to an admissible quantitative idempotent length bound. There is no claim of practical running time.

Theorem 35.3 describes **the spectrum itself**, with cap or without: it is closed, well-ordered, of order type $\omega^\omega$. Its $j$-th derived set is exactly the set of sums of $j+1$ positive elements from that same spectrum. This is stronger than an inclusion in the ambient binary Fourier spectrum. Corollary 35.5 gives the corresponding sharp leading coefficient in the maximum affine support rank at a fixed norm, determined by the intrinsic additive length.

These statements and proofs are in [Section 35](sections/10-trade-closure.tex); the bounded-rank-excess core reduction is Theorem 32.1 in [the realization section](sections/08-realization.tex). The earlier normalized low-volume results in this repository and the Lean proof of the repeated-block gaps conjecture remain separate.

## The harmonic-analysis theorem

For a fixed integer $N\ge2$, let $\mathcal S_N$ be the normalized Fourier algebra norms of integer-valued functions on finite abelian groups killed by $N$. Equivalently, use the absolute mass of measures with integer-valued transforms. Theorem 1.1 states closedness, well-ordering, the same ordinal type $\omega^\omega$, and exact finite derivatives

$$\mathcal S_N^{(j)}=(j+1)\mathcal S_N^+ \quad(j\ge1).$$

Proposition 9.1 identifies the same numerical set for integer-valued Fourier–Stieltjes functions on locally compact abelian groups killed by $N$. Theorem 5.1 addresses the loss of closedness and well-ordering for unbounded-exponent classes under the closure hypotheses stated in the text. Theorem 4.1 supplies finite membership certificates and computable right-hand gaps for algebraic targets. See [the foundations](sections/02-foundations.tex).

For a simple illustration, take two independent $j$-dimensional binary coordinate subspaces, each carrying normalized Haar mass with opposite signs. Their only overlap is the origin, where cancellation removes $2\cdot2^{-j}$. Their sum has norm $2-2^{1-j}$, approaching $1+1$ strictly from below. The general controlled-overlap lemma makes this construction for arbitrary positive norms while preserving integer transforms. Its converse comes from the bounded-length cluster decomposition.

## Proof boundary and attribution

The analytic input is Sanders, *Bounds in Cohen's Idempotent Theorem*, J. Fourier Anal. Appl. 26 (2020), article 25 ([DOI](https://doi.org/10.1007/s00041-020-09732-y)), Theorem 1.1 for integer-valued functions and the binary refinement in Theorem 11.1. For norm at most $M$, this gives a uniform admissible count $L(M)$ of signed character–Haar terms independent of the group size. The finite-certificate and trade decision bounds use an effective admissible choice of $L(M)$; the manuscript derives bounds in that parameter, not a better idempotent theorem. Proposition 9.1 uses the locally compact extension. The proofs of the exact derivative and trade-cluster results are written in this manuscript.

Keep these spectra distinct from Boolean Schur idempotent norms (operator norms of masks) or just indicator norms on finite groups. The cited predecessors are the quantitative decomposition of Green–Sanders and Sanders, the small-idempotent-norm literature, and the prior trade-volume and affine-type work of Krotov and of Ghorbani–Kamali–Khosrovshahi–Krotov. The [bibliography](sections/10-bibliography.tex) and [dated targeted review](archive/Literature-and-Proof-Audit.md) preserve the historical sources. This is not a historical-priority clearance.

## Remaining questions in the full edition

The manuscript also contains counting results, rank geometry, and profile-body calculations. Section 44 bounds a five-cycle distance; the exact value for unrestricted neutral trade presentations remains open. Section 43 leaves some finite union calculations and higher-label polyhedrality questions open. Section 42 does not settle the exact least missing ambient norm. These are separate from the all-strength decision and exact derivative claims.

The dated audit is an older edition and records its own then-open questions; it is not an audit of later Sections 35–44. The original manuscript, source files, and check outputs are preserved byte-for-byte; no new full proof audit or Lean formalization is asserted.
