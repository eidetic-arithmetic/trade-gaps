# Dependencies and import manifest

The modular proof targets the official Linux x86-64 release of Lean 4.19.0, commit 6caaee842e94. Its only external Lean import is Std, distributed with Lean. The development uses Lean's core arithmetic tactics, classical reasoning, and the quotient infrastructure. Every local import is listed below. The supplemental scripts use Python's standard library. The verification driver requires Bash, Python 3, ordinary Unix utilities and writable temporary storage.

| Use | Official compiler archive | SHA-256 of the downloaded archive |
| --- | --- | --- |
| Modular project and 4.19 standalone | [Lean 4.19.0](https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst) | `6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe` |
| Platform-version standalone | [Lean 4.33.1](https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst) | `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235` |

The 4.33.1 compiler identifies itself as commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Left to Solve identified google-deepmind/formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53 as its pin at the time of preparation. Its toolchain file specifies 4.33.1. The proof and its kernel audit run against the standard library. Mathlib, a network service and an external arithmetic solver are unnecessary. A text search of the Mathlib v4.19.0 sources for Reed–Muller, Kasami and Tokura returned no hits; the needed geometry is proved here.

## Direct imports by local module

| Module | Direct imports |
| --- | --- |
| `Audit` | `Coordinate`, `Window`, `SecondBand`, `Witnesses` |
| `AuditComplete` | `GapsComplete` |
| `Binomial` | `Classification` |
| `Classification` | `Moments` |
| `Coordinate` | `Projection` |
| `Cube` | `Std` |
| `Examples` | `Classification`, `FourTests` |
| `FourTests` | `Separation` |
| `GapsAffine` | `GapsQuadratic` |
| `GapsBinary` | `GapsSplitting` |
| `GapsBinaryGap` | `GapsBinaryMinimum` |
| `GapsBinaryMinimum` | `GapsGeometry` |
| `GapsClassical` | `GapsUniform`, `GapsReedMuller`, `GapsGeometry` |
| `GapsComplete` | `GapsThreeFlats`, `GapsClassical` |
| `GapsCore` | `Coordinate`, `Window` |
| `GapsDenseStep` | `GapsFlatRestriction` |
| `GapsDescent` | `GapsFiber` |
| `GapsFiber` | `GapsBinaryGap` |
| `GapsFlatJoin` | `GapsFlatSets` |
| `GapsFlatRestriction` | `GapsToggle` |
| `GapsFlatSets` | `GapsDenseStep` |
| `GapsFlatTranslate` | `GapsFlatJoin` |
| `GapsGeometry` | `GapsReduction`, `GapsReedMuller` |
| `GapsMoments` | `GapsBinary` |
| `GapsProgress` | `GapsReduction`, `GapsReedMuller` |
| `GapsQuadratic` | `GapsMoments` |
| `GapsReduction` | `GapsBinary`, `GapsWitness` |
| `GapsReedMuller` | `GapsAffine` |
| `GapsSplitting` | `GapsCore` |
| `GapsThreeFlats` | `GapsTripleQuarter` |
| `GapsToggle` | `GapsDescent` |
| `GapsTriple` | `GapsFlatTranslate` |
| `GapsTripleQuarter` | `GapsTriple` |
| `GapsUniform` | `GapsWitness` |
| `GapsWitness` | `GapsCore` |
| `Moments` | `NormalForm` |
| `NormalForm` | `Cube` |
| `Projection` | `Examples` |
| `Realization` | `Examples` |
| `SecondBand` | `Binomial` |
| `Separation` | `Cube` |
| `Window` | `Projection` |
| `Witnesses` | `Realization`, `Binomial` |
