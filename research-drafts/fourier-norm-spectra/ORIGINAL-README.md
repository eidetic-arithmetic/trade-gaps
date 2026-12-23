# Fourier Norm Spectra and the Arithmetic of Combinatorial Trades

The reproduction instructions below refer to the [original source package](https://github.com/jasongray1649/Math/tree/fd35e4eb420ff9fb69e408cbcfb16e5bd748b8b1/papers/07-Fourier-Norm-Spectra/Fourier-Norm-Spectra-and-Trades).
Jason Gray, November 2026.

The mathematical investigation, proofs, computational checks, and manuscript preparation were carried out by Astra (OpenAI) at the direction of Jason Gray.

This extended revision consolidates and supersedes the preceding Fourier-norm manuscripts. It is a research preprint, not an independently refereed publication.

## Distance to the five-cycle

Section 44 bounds the unrestricted sup-norm distance from the five-cycle to the neutral trade body between 1/135 and 1/107. Two cyclic-cover constructions realize the upper endpoint in the closed body. The exact distance is 1/107 for the subclass admitting presentations with at most four active labels at each coordinate. Determining whether fully active coordinates improve the unrestricted distance remains open. Run `python3 checks/10-profile-bodies/five_cycle.py` for the exact subset counts, mixture and local charge checks.

## Intersection-profile bodies

Section 43 proves that all four-label trade signatures yield the same 11-dimensional polytope as the ambient binary model. It gives its inequalities, a constructive decomposition and its exact labelled volume, 67/42,577,920. One rational vertex never occurs at finite height with neutral signs. Its optimal error is 1/h when 4 divides h. The sorted fourth-band counting coefficients still require a finite union calculation.

For all bands the section gives a binary or coloured-graph rank-cone membership test and identifies an exposed face with a full normalized rank cone on one fewer label. The 15-dimensional anchored face at five trade labels has exact volume 137/10,461,394,944,000. For each fixed m, ambient polyhedrality is equivalent to polyhedrality of the entire m-variable closed binary rank cone. The permutation-symmetric ambient section in every band is an explicit simplex of volume 1/((m-1)!)². All its vertices are classified for the neutral and maximal trade signatures in every band. The first signature-dependent trade geometry occurs at five labels, with the neutral body at distance at least 1/522 from the five-cycle profile. The maximal body has strictly greater labelled volume than the neutral body at every band from five onward. At six labels the doubled triangle and K4 covers give symmetric limits that no finite trade attains. A reduction using torsion-free sofic groups proves that rational membership is not recursively enumerable across bands in either model, even for neutral trade signatures. Polyhedrality of the entire six-label ambient and five-label trade bodies remains unresolved.

Run `python3 checks/10-profile-bodies/verify.py` for finite dimension and parity checks. With PyNormaliz 2.24 installed, run `python3 checks/10-profile-bodies/volume4.py` to reproduce the volume and check a triangulation by exact integer determinants. Run `python3 checks/10-profile-bodies/rankface.py` in the same environment to verify the five-label face.

## Sharp separation and small binary norms

Sections 41 and 42 contain the new proofs. The least integer center of full-order discrepancy is four. For each integer m >= 4 there are order t^(2^m-m-1) isolated ambient norms missing from trades in every fixed left neighborhood of m. The proof uses one doubled amplitude and counts the signs of the separated mixed differences. The older equal-amplitude Fano theorem remains a distinct result.

The ambient, integral and simple spectra agree through two in every dimension. The proof splits integer multiplicities while preserving Walsh divisibility and handles the remaining quadratic parity class on six-dimensional slices. The least individual missing norm is strictly between two and four; its exact value is open. The ambient and integral spectra also agree near 5/2, with precisely the three positive deficit numerators 1, 3 and 5 up to powers of two. This gives 4t + O(1) grid values through every fixed threshold from 5/2 up to but excluding 11/4.

Run `python3 checks/09-sharp-separation/verify.py` for the new exact checks. All earlier Python verification suites and all three C++ census programs were rerun. Their published outputs matched the archived files.

## Results in the preceding anchor-free edition

- Anchor-free numerical spectrum separation: full-order isolated missing norms arbitrarily close to every integer m >= 7, improving the previous threshold of nine. The odd parts of the signed independent-interaction coefficients recover the subset sizes in the seven-label core; submodularity recovers the Fano incidence pattern, and the stable characteristic obstruction excludes every competing trade. The first missing norm is strictly below seven; its exact value remains unknown.
- Consequently the unrestricted binary ambient leading coefficient exceeds the trade leading coefficient for all integer bands m >= 7. The prior convex-volume formulas and all earlier results are retained.
- Exact intrinsic local counting exponents at every integral and simple trade value. A weighted integral identity gives strict nonvanishing of all independent-sign mixed differences for arbitrary positive multiplicities. The new payload construction realizes the lower bounds at all sufficiently large strengths.
- Exact full-order jump locations within each binary band, with a lower-order bound away from these centers. The integer-band leading coefficients persist through the first half of each band.
- The ambient intersection body for m <= 5 is an explicit projection of the classified rational linear-rank cone. This gives an exact terminating rational-volume algorithm for the fourth- and fifth-band ambient leading constants. The actual numerical evaluation has not been carried out.
- A complete finite census of norms below two on F_2^5: 0, 1, 3/2, 7/4, 15/8, 31/16. It is not a proof of a dimension-free small-norm classification.

The earlier closedness, derived-set, support rank, finite decision, multiplicity-dependent exponent, first-band nonbinary constant, third-band binary constant and general unrestricted binary leading-volume theorems are retained. The new arguments use the prior cluster and trade-cluster separation theorems, Sanders's quantitative idempotent theorem, and, for the rational-volume algorithm only, the established rank-cone classification of Dougherty, Freiling and Zeger. That edition left open the exact smallest missing norm, the optimal separation threshold, higher-band volume evaluations, smaller-cap constants above three, general noninteger leading limits, and higher-band nonbinary constants. Sections 41 and 42 give the current results. No historical-priority clearance, independent referee review, or Lean certification is claimed.

## Build
Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` at least twice (repeat if the table of contents changes). Alternatively use `tectonic paper.tex`. A standard TeX Live installation with AMS, Latin Modern, booktabs, microtype, geometry, hyperref, mathrsfs, fancyhdr is sufficient. All numbered statements and bibliography are in `sections/`.

## Checks
The prior suites and their recorded outputs in `checks/01-topology` through `checks/06-closure-and-third-band` are preserved, including the archived original literature audit. Their recorded outputs were reproduced in this edition. Python 3, NumPy, SymPy, and mpmath are sufficient for those earlier Python suites; the 4-cube census in `06-closure-and-third-band/census.cpp` uses C++.

The new `python checks/07-spectrum-separation/verify.py` uses the Python standard library and was run for this edition. See `verification.txt` in that directory. The checks establish finite instances of the identities and constructions; the general claims depend on the proofs, not an extrapolation of finite tests.

## Anchor-free checks and census
Run `python checks/08-anchor-free-and-local/verify.py` from the source root. This checks 29,210 affine relative-sign spaces for j=2,...,7, 732 exact positive-weight mixed differences, all 5,040 Fano relabellings and the parameter and gap identities for 7, 8 and 9 labels. To rerun the dimension-five census, change into `checks/08-anchor-free-and-local/`, compile `low.cpp` and `low5.cpp` with `g++ -O3 -std=c++17`, then run the first program followed by the second; the first creates `low4.bin`, an 8.4 MB temporary table, which may be deleted afterwards. The recorded text outputs are included. The new suite was executed in this edition. The old archived Section 13 is retained for provenance. No independent proof audit of all earlier sections was undertaken.
