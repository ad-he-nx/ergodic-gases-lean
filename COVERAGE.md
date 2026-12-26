# Lean coverage by result

[Preprint](paper/Ergodic-Gases.pdf) · [Original index](paper/Result-index.csv) · [Declaration references](paper/Lean-references.csv) · [Seven comparison statements](README.md#statements-selected-for-palomar)

The **archive** column follows the index on pp. 114 to 120 of the [v2 preprint](https://zenodo.org/records/25666076). It describes the original Lean 4.28.0 sources. The **comparison** column specifies the conclusions selected for Palomar in this Lean 4.36.0 port. A blank comparison entry means the result has no separate claim in this submission. Some of those results enter the proofs as lemmas.

| Part | Proved | Partial | No Lean proof |
|---|---:|---:|---:|
| A | 3 | 0 | 0 |
| I | 1 | 13 | 1 |
| II | 8 | 3 | 4 |
| IIb | 13 | 0 | 0 |
| III | 10 | 0 | 0 |
| **Total** | **35** | **16** | **5** |

[Details of the 16 partial proofs](#partial-proofs-in-the-v2-archive)

## Limits of the claims

- **Part A.** The comparison covers the physical two-particle models and the rescaling criterion. The analytic approximation is given by an existence statement. Its proof supplies the concrete sequence. The wider archive includes the classification for positive masses and the stronger equal-mass result for every positive strength.
- **Part I.** Only Proposition 10 is selected. Its three statements concern a local obstruction, sharpness and a global curvature obstruction. The partial results in the full archive have restrictions on the models, regularity or conclusions. In particular, the Bernoulli assertions, the general rectangle and the three-particle dynamics in Theorem 2 remain outside the formal proof.
- **Parts II and IIb.** Neither part is selected. The full archive leaves the invariant-curve arguments in Part II open. Part IIb, Theorem 13 proves a conditional implication. Persistence of area is a hypothesis.
- **Part III.** One statement combines specific conclusions across five numbered results. It establishes shell nonergodicity, Maxwellian concentration, preparation estimates and predictions on growing time intervals. It gives the supremum of the damping exponents as 1. It does not assert that the exponent 1 is attained or that arbitrary initial conditions equilibrate.

The five entries with **no Lean proof** are Part I, Proposition 7 and Part II, Corollary 2, Lemmas 4 and 5, and Proposition 7. The index page for each row gives the precise restrictions and missing arguments. File names in the [declaration references](paper/Lean-references.csv) refer to the full Zenodo distribution.

## Part A

| Result | Topic | Archive | Comparison | Index page |
|---|---|---|---|---:|
| [Theorem 1](paper/Ergodic-Gases.pdf#page=3) | Two repulsive interactions | Proved | [Two physical models](Challenge.lean#L691) | [114](paper/Ergodic-Gases.pdf#page=114) |
| [Lemma 2](paper/Ergodic-Gases.pdf#page=4) | Polynomial inequalities | Proved | [Identities and inequalities](Challenge.lean#L701) | [114](paper/Ergodic-Gases.pdf#page=114) |
| [Corollary 3](paper/Ergodic-Gases.pdf#page=18) | Prescribed momentum | Proved | [Rescaling criterion](Challenge.lean#L711) | [114](paper/Ergodic-Gases.pdf#page=114) |

## Part I

| Result | Topic | Archive | Comparison | Index page |
|---|---|---|---|---:|
| [Theorem 1](paper/Ergodic-Gases.pdf#page=19) | An interval without a wall field | Partial |  | [114](paper/Ergodic-Gases.pdf#page=114) |
| [Theorem 2](paper/Ergodic-Gases.pdf#page=20) | Periodic gases | Partial |  | [114](paper/Ergodic-Gases.pdf#page=114) |
| [Corollary 3](paper/Ergodic-Gases.pdf#page=20) | The interval and the square | Partial |  | [114](paper/Ergodic-Gases.pdf#page=114) |
| [Theorem 4](paper/Ergodic-Gases.pdf#page=21) | Positive changes of time | Partial |  | [114](paper/Ergodic-Gases.pdf#page=114) |
| [Lemma 5](paper/Ergodic-Gases.pdf#page=22) | Comparison across a passage | Partial |  | [114](paper/Ergodic-Gases.pdf#page=114) |
| [Lemma 6](paper/Ergodic-Gases.pdf#page=24) | Contracting tangents | Partial |  | [114](paper/Ergodic-Gases.pdf#page=114) |
| [Proposition 7](paper/Ergodic-Gases.pdf#page=25) | Continuous phases | **No Lean proof** |  | [114](paper/Ergodic-Gases.pdf#page=114) |
| [Proposition 8](paper/Ergodic-Gases.pdf#page=27) | Twisted eigenfunctions | Partial |  | [115](paper/Ergodic-Gases.pdf#page=115) |
| [Lemma 9](paper/Ergodic-Gases.pdf#page=35) | Analytic interpolation | Partial |  | [115](paper/Ergodic-Gases.pdf#page=115) |
| [Proposition 10](paper/Ergodic-Gases.pdf#page=39) | Pair sums | Proved | [Three obstruction and sharpness statements](Challenge.lean#L721) | [115](paper/Ergodic-Gases.pdf#page=115) |
| [Theorem 11](paper/Ergodic-Gases.pdf#page=44) | Excursion tails | Partial |  | [115](paper/Ergodic-Gases.pdf#page=115) |
| [Theorem 12](paper/Ergodic-Gases.pdf#page=46) | Physical rates and deviations | Partial |  | [115](paper/Ergodic-Gases.pdf#page=115) |
| [Theorem 13](paper/Ergodic-Gases.pdf#page=48) | Analytic tests and slow mixing | Partial |  | [115](paper/Ergodic-Gases.pdf#page=115) |
| [Proposition 14](paper/Ergodic-Gases.pdf#page=49) | Cubic contraction | Partial |  | [115](paper/Ergodic-Gases.pdf#page=115) |
| [Corollary 15](paper/Ergodic-Gases.pdf#page=51) | Nonergodic energies | Partial |  | [115](paper/Ergodic-Gases.pdf#page=115) |

## Part II

| Result | Topic | Archive | Comparison | Index page |
|---|---|---|---|---:|
| [Theorem 1](paper/Ergodic-Gases.pdf#page=54) | Nonergodicity at other energies | Partial |  | [116](paper/Ergodic-Gases.pdf#page=116) |
| [Corollary 2](paper/Ergodic-Gases.pdf#page=55) | Other flat tori | **No Lean proof** |  | [116](paper/Ergodic-Gases.pdf#page=116) |
| [Proposition 3](paper/Ergodic-Gases.pdf#page=55) | Uniqueness of the energy | Partial |  | [116](paper/Ergodic-Gases.pdf#page=116) |
| [Proposition S1](paper/Ergodic-Gases.pdf#page=56) | Curvature on the periodic plane | Proved |  | [116](paper/Ergodic-Gases.pdf#page=116) |
| [Proposition S2](paper/Ergodic-Gases.pdf#page=56) | Shifted levels and measures | Proved |  | [116](paper/Ergodic-Gases.pdf#page=116) |
| [Proposition S3](paper/Ergodic-Gases.pdf#page=57) | Small invariant sets | Proved |  | [116](paper/Ergodic-Gases.pdf#page=116) |
| [Theorem S4](paper/Ergodic-Gases.pdf#page=58) | The smooth negative range | Proved |  | [116](paper/Ergodic-Gases.pdf#page=116) |
| [Theorem S5](paper/Ergodic-Gases.pdf#page=60) | Negative elliptic return | Proved |  | [116](paper/Ergodic-Gases.pdf#page=116) |
| [Proposition S6](paper/Ergodic-Gases.pdf#page=62) | Scattering angles | Proved |  | [117](paper/Ergodic-Gases.pdf#page=117) |
| [Proposition S7](paper/Ergodic-Gases.pdf#page=62) | The straight closed geodesic | Proved |  | [117](paper/Ergodic-Gases.pdf#page=117) |
| [Proposition S8](paper/Ergodic-Gases.pdf#page=63) | Initial conditions on a diagonal | Proved |  | [117](paper/Ergodic-Gases.pdf#page=117) |
| [Lemma 4](paper/Ergodic-Gases.pdf#page=65) | Cubic twist criterion | **No Lean proof** |  | [117](paper/Ergodic-Gases.pdf#page=117) |
| [Lemma 5](paper/Ergodic-Gases.pdf#page=68) | Exterior excursion | **No Lean proof** |  | [117](paper/Ergodic-Gases.pdf#page=117) |
| [Lemma 6](paper/Ergodic-Gases.pdf#page=70) | Maximum of the phase | Partial |  | [117](paper/Ergodic-Gases.pdf#page=117) |
| [Proposition 7](paper/Ergodic-Gases.pdf#page=77) | High energy on flat tori | **No Lean proof** |  | [117](paper/Ergodic-Gases.pdf#page=117) |

## Part IIb

| Result | Topic | Archive | Comparison | Index page |
|---|---|---|---|---:|
| [Theorem 1](paper/Ergodic-Gases.pdf#page=80) | Angular profile | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Theorem 2](paper/Ergodic-Gases.pdf#page=81) | Counting primitive periodic orbits | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Theorem 3](paper/Ergodic-Gases.pdf#page=82) | Location and spacing of the centers | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Theorem 4](paper/Ergodic-Gases.pdf#page=84) | Intervals with two periodic orbits | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Corollary 5](paper/Ergodic-Gases.pdf#page=85) | Length in the energy parameter | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Proposition 6](paper/Ergodic-Gases.pdf#page=85) | A section for the two flows | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Theorem 7](paper/Ergodic-Gases.pdf#page=86) | Approximate first integral | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Corollary 8](paper/Ergodic-Gases.pdf#page=87) | Volume remaining near the orbit | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Theorem 9](paper/Ergodic-Gases.pdf#page=87) | Two-sided escape | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Theorem 10](paper/Ergodic-Gases.pdf#page=88) | Lower bounds from long visits | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Theorem 11](paper/Ergodic-Gases.pdf#page=89) | Confinement to every finite order | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Theorem 12](paper/Ergodic-Gases.pdf#page=89) | Physical correlations | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |
| [Theorem 13](paper/Ergodic-Gases.pdf#page=90) | Persistent area implies nonergodicity | Proved |  | [118](paper/Ergodic-Gases.pdf#page=118) |

## Part III

| Result | Topic | Archive | Comparison | Index page |
|---|---|---|---|---:|
| [Theorem 1](paper/Ergodic-Gases.pdf#page=93) | Equilibrium and a fixed initial density | Proved | [Shell, concentration and fixed preparation estimates](Challenge.lean#L760) | [119](paper/Ergodic-Gases.pdf#page=119) |
| [Theorem 2](paper/Ergodic-Gases.pdf#page=99) | Cube-root window | Proved | [Cube-root window and prepared sets](Challenge.lean#L760) | [119](paper/Ergodic-Gases.pdf#page=119) |
| [Theorem 3](paper/Ergodic-Gases.pdf#page=99) | Sublinear powers | Proved | [Sublinear and nearly linear windows](Challenge.lean#L760) | [119](paper/Ergodic-Gases.pdf#page=119) |
| [Lemma 4](paper/Ergodic-Gases.pdf#page=104) | Extrapolation of a power sum | Proved |  | [119](paper/Ergodic-Gases.pdf#page=119) |
| [Theorem 5](paper/Ergodic-Gases.pdf#page=104) | Bounds on the time and the distance | Proved |  | [119](paper/Ergodic-Gases.pdf#page=119) |
| [Proposition 6](paper/Ergodic-Gases.pdf#page=105) | The cost of a finite sample | Proved |  | [119](paper/Ergodic-Gases.pdf#page=119) |
| [Corollary 7](paper/Ergodic-Gases.pdf#page=105) | Supremum of exponents | Proved | [Supremum of damping exponents](Challenge.lean#L760) | [119](paper/Ergodic-Gases.pdf#page=119) |
| [Corollary 8](paper/Ergodic-Gases.pdf#page=106) | Physical observations | Proved | [Predictions for the prepared families](Challenge.lean#L760) | [119](paper/Ergodic-Gases.pdf#page=119) |
| [Proposition 9](paper/Ergodic-Gases.pdf#page=106) | Equilibrium fluctuations | Proved |  | [120](paper/Ergodic-Gases.pdf#page=120) |
| [Proposition 10](paper/Ergodic-Gases.pdf#page=107) | Two finite time intervals | Proved |  | [120](paper/Ergodic-Gases.pdf#page=120) |

## Partial proofs in the v2 archive

These entries describe the full distribution on Zenodo. None of the 16 partial results is a target in the comparison.

| Result | Covered by the original Lean proofs | Outside those proofs |
|---|---|---|
| I, Theorem 1 | Unit masses on the wall-free interval, including reflected motion, mixing of all orders and positive entropy at each positive time. | Unequal masses and Bernoulli isomorphism. |
| I, Theorem 2 | Two particles on the square of side $\pi$, including the classification in item 4 and mixing in the irrational case of item 3. | General rectangles, three-particle dynamics and the Bernoulli assertions. |
| I, Corollary 3 | The square classification, including all positive strengths for equal masses. On the interval, mixing of all orders and a positive time-one entropy witness. | The Bernoulli assertion. |
| I, Theorem 4 | Ergodicity and a positive time-one entropy witness for positive continuous clocks on finite position covers of the original metrics. Positive Dini clocks give mixing of all orders. | The full metric class and the Bernoulli conclusion. |
| I, Lemma 5 | Passage estimates for the caps in Part A and the wall-free constructions. | The extension to arbitrary disks. |
| I, Lemma 6 | Cubic contraction for returning Jacobi data in the Part A metrics. | The larger metric class and the assertion for every decaying tangent, including all nonreturning trajectories. |
| I, Proposition 8 | Exclusion of twisted eigenfunctions for positive Dini clocks on the common relative cover of the original metrics. | The argument for a general lattice. |
| I, Lemma 9 | The analytic approximants for Part A and the wall-free construction. | Isometry-equivariant interpolation on arbitrary lattices. |
| I, Theorem 11 | Both limits and a measurable turn measure on the common cover for the reference mechanical clock, for smooth and sufficiently late analytic examples. | The calculation by section flux on an arbitrary disk. |
| I, Theorem 12 | Rates on the relative cover and both Part A models, including all positive square mass pairs and all momenta, with derivatives of lifted tests. Bounds on the cover also hold for positive continuous clocks. | The other physical geometries in the statement. |
| I, Theorem 13 | The residual obstruction to faster mixing for entire position tests on the square of side $\pi$. Irrational mass fractions give mixing of all orders. | Bernoulli isomorphism, other rectangles and the three-particle case. |
| I, Proposition 14 | The returning-field estimate, optimality in the smooth model and Dini conclusions for the original metrics. | The extension to arbitrary disks and all decaying data. |
| I, Corollary 15 | Item 1 for the smooth wall-free interval with unit masses and for the original smooth square with equal masses at every momentum. Part IIb treats reduced periodic returns. | The analytic case of item 1, the nonergodicity and measure estimate in item 2, and other geometries. |
| II, Theorem 1 | Part 1 via Theorem S4, together with the separate results on the remaining energy regimes listed in the index. | The invariant-curve arguments needed for the full conclusion. |
| II, Proposition 3 | Uniqueness for horizontal and vertical periods with explicit polar charts and a one-turn tangent condition. | The geometric extension to a general smooth disk and an arbitrary lattice. |
| II, Lemma 6 | The limiting shape equation and the unique nondegenerate maximum after rescaling. | The smooth exterior branch and its differentiated asymptotics. |
