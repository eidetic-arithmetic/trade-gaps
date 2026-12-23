# Reproduction and verification record

This archival draft was assembled on 23 December 2026. Its PDF and all 21 LaTeX section files, including the bibliography, match the original November source package at Git object identity. The 39 original finite-check source and output files, the dated targeted literature/proof audit and the earlier anchored-separation source are recovered at the same original import revision. The current and archival original READMEs are separately preserved. The manifest covers 66 exact source payload files.

## Build and check instructions

From this directory:
~~~
sha256sum -c SHA256SUMS
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
~~~
Repeat the TeX build if table-of-contents references change. The TeX dependency list and finite-check instructions appear in [ORIGINAL-README.md](ORIGINAL-README.md), including Python, NumPy, SymPy, mpmath, C++17 and the optional PyNormaliz 2.24 volume scripts.

For the topological and all-strength trade claims start with:
~~~
python3 checks/01-topology/verify.py
python3 checks/01-topology/check_extensions.py
python3 checks/06-closure-and-third-band/verify.py
~~~
See their original output logs in those directories. These finite checks test particular identities, small examples, constructions and census cases. The general argument of Theorem 35.4 uses an effective finite-search bound; the supplied scripts do not implement enumeration for an arbitrary input dyadic target and do not certify the general theorem. This archival release verifies exact source transfer and SHA-256 identity. It retains the original recorded run outputs but does **not** claim a fresh execution of every archived suite, a fresh TeX build, or a new independent proof audit.

## Principal proof map

| Claim | Written source | Imported input / verification boundary |
| --- | --- | --- |
| Exact finite derived sets, Theorem 1.1 | [Introduction](sections/01-introduction.tex), [§§2–3](sections/02-foundations.tex) | Sanders's uniform signed-coset length and finite-group Fourier identities; written cluster and overlap arguments |
| Effective finite-group norm-value certificates and right-hand gap, Theorem 4.1 | [§4](sections/02-foundations.tex) | Given a valid effective coset bound; exact algebraic finite comparisons |
| Locally compact extension, Proposition 9.1 | [Foundations](sections/02-foundations.tex) | Sanders's LCA result; not a new decomposition theorem |
| Binary integral and simple trades, normalization and overlap | [Trades](sections/03-trades.tex) | Coordinate model and Walsh divisibility |
| Rank-excess core reduction, Theorem 32.1 | [Realization](sections/08-realization.tex) | General written Boolean-polynomial argument; cap preserved |
| Same-strength clusters, Theorem 35.1 and Corollary 35.2 | [Trade-cluster proof](sections/10-trade-closure.tex) | Imported effective length bound; the cluster argument must preserve the original Hamming-coordinate moment equations and multiplicities |
| Intrinsic derived sets, finite membership test, and sharp rank slope, Theorem 35.3, Theorem 35.4 and Corollary 35.5 | [Trade-cluster proof](sections/10-trade-closure.tex) | Bounds relative to the effective coset-decomposition input; finite search need not be efficient |

No complete Lean proof of these new theorem statements is bundled. The separate original repeated-block gaps proof in this repository does not verify the larger Fourier/trade-spectra manuscript.

## Source integrity

The [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) table records all payload paths, original revision, source path, exact Git object ID and SHA-256. It is an archival provenance record, not evidence of external historical priority. The existing paper/, lean/ and earlier research draft files were not changed.
