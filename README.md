# Ergodic two-particle gases and equilibration without ergodicity

*On Barry Simon’s Problems 2A and 2B*

Adam Henriksson · Revised 26 December 2026

[Preprint](paper/Ergodic-Gases.pdf) · [LaTeX](paper/Ergodic-Gases.tex) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Coverage by result](COVERAGE.md) · [Palomar metadata](formalization.yaml)

Two particles with a smooth repulsive interaction can move ergodically on a reflecting interval and on a periodic square. On the interval the energy is zero. On the square the energy is $|P|^2/4$, where $P$ is the total momentum. Both constructions admit real analytic interactions.

A different model illustrates equilibration without ergodicity. For $N$ equal masses on a ring at zero total momentum, every ergodic component has microcanonical measure zero. For selected nonuniform preparations, the empirical distribution of position and velocity approaches the Maxwellian prediction on time intervals that grow with $N$.

Both questions originate in [Barry Simon’s *Fifteen problems in mathematical physics*](https://math.caltech.edu/SimonPapers/R27.pdf#page=4), p. 428.

## Statements selected for Palomar

The [comparison](comparator.json) covers seven Lean statements from Parts A, I and III. Each link in the middle column opens the statement in the `ErgodicGases` namespace. The last column links to the underlying proof.

| Preprint | Statement | Result |
|---|---|---|
| A, Theorem 1 | [`two_particle_gases`](Challenge.lean#L691) | [Reflecting interval and periodic square](Gases/PhysicalTheorem.lean#L41). For a fixed interaction the exceptional square momenta lie in a countable union of proper affine lines. |
| A, Lemma 2 | [`polynomial_bounds`](Challenge.lean#L701) | [Polynomial identities and inequalities](Gases/Derivatives.lean#L61), including the derivative factorization on the diagonal. |
| A, Corollary 3 | [`prescribed_momentum`](Challenge.lean#L711) | [Rescaling at fixed momentum](Gases/New/CenterCorollary.lean#L86). For nonresonant $P$, at most countably many positive strengths are exceptional. Resonance precludes ergodicity. |
| I, Proposition 10 | [`local_obstruction`](Challenge.lean#L721) | [Third derivatives cannot match](PairSums/Jets.lean#L43). Matching second derivatives forces equality of the three masses. |
| I, Proposition 10 | [`equal_mass_sharpness`](Challenge.lean#L728) | [Sharpness at order two](PairSums/Sharp.lean#L38) for smooth even periodic profiles in the stated parameter range. |
| I, Proposition 10 | [`global_obstruction`](Challenge.lean#L737) | [Integral inequalities and positive curvature](PairSums/TieResult.lean#L66) somewhere on each of the three tie lines. |
| III, selected conclusions of Theorems 1 to 3 and Corollaries 7 and 8 | [`ring_equilibration`](Challenge.lean#L760) | [Nonergodicity, Maxwellian concentration, preparation estimates and finite observations](Gases/New/Kinetic.lean#L48). The damping window admits every power $N^\alpha$ with $0<\alpha<1$. The supremum of the exponents is 1. |

The ring theorem assumes $0<\kappa\leq 1/100$ and $0<\varepsilon\leq 1/2$. It specifies the equations of motion, the shell measure, the allowed preparations and the observation windows. It leaves attainment of the exponent 1 open.

## Scope of the Lean proofs

The [v2 archive](https://zenodo.org/records/25666076) contains a larger formalization. Its [index on pp. 114 to 120](paper/Ergodic-Gases.pdf#page=114) classifies **35 of 56 numbered results as proved in Lean, 16 as partly proved and 5 as unformalized**. A proved implication retains its hypotheses.

Parts II and IIb and the general mass classification lie outside the seven comparison statements. The Bernoulli assertions in Part I and the invariant-curve arguments in Part II remain unformalized even in the full archive. The [coverage table](COVERAGE.md) lists all 56 results alongside the claims selected for Palomar.

## Reproducing the checks

This repository ports the proof dependencies for the selected statements from Lean 4.28.0 and Mathlib v4.28.0 to Lean 4.36.0 and Mathlib v4.36.0. The [manifest](lake-manifest.json) pins the dependency revisions. The PDF, LaTeX source and result index are unchanged from v2.

```sh
lake exe cache get
lake build
lake env lean CheckSubmission.lean
lake comparator --config comparator.json
```

The port collects the model definitions in [Gases/Models.lean](Gases/Models.lean). The original quotient flows are in [Gases/QuotientFlows.lean](Gases/QuotientFlows.lean). [Challenge.lean](Challenge.lean) contains the same definitions and imports only Mathlib. Its seven `sorry` placeholders mark the statements for comparison. [Solution.lean](Solution.lean) proves them from the ported sources. The first theorem supplies the analytic sequence through `Approx.geoLog`. The ring theorem supplies the flow through `RingGas.physical`.

[Local Lean output](Statements.txt) lists the seven statements and their axiom dependencies. Each uses only `propext`, `Classical.choice` and `Quot.sound`. A Palomar run applies to the specific commit and configuration shown in its report.

## Authorship and review

AI tools assisted with research, programming, writing and formalization. GPT-6.3 Astra made the main AI contributions to the proof. OpenAI Codex (GPT-6) prepared the Lean 4.36.0 port and comparison statements. The preprint has not undergone peer review.

[Creative Commons Attribution 4.0 International](LICENSE)

## Versions

| Version | Date |
|---|---|
| [v1](https://zenodo.org/records/25637074) | 25 Dec 2026 |
| [v2](https://zenodo.org/records/25666076) | 26 Dec 2026 |
