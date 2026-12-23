# Grossman-Katz research lab

**Lean 4.28.0 . Mathlib v4.28.0 . part of gcc-lean-lab (`lean_lib GrossmanKatz`, source in `parts/gk`)**

This library formalizes Michael Grossman and Robert Katz's *Non-Newtonian Calculus*
(1972), Michael Grossman's later work on nonlinear and bigeometric calculus, and Jane
Grossman's *Meta-Calculus* (1981). Jane Grossman, Michael Grossman and Robert Katz
wrote the books on weighted calculus (1980) and averages (1983).
[The source map](docs/SourceMap.md) links all six books to Lean declarations.

The proofs cover generated arithmetic, derivatives, integrals, the fundamental
theorems, means, least squares and changes of coordinates. Related topics include
Jackson and Hilger calculus, the Volterra product integral, Maslov dequantization,
fractional integrals and the Cantor staircase. The team used AI assistance in
the Lean formalization.
Use the Lean statements to determine exactly what the proofs establish.

## Read by question

| Question | Source | What it verifies |
|---|---|---|
| Can a positive mixture explain five readings within a specified error? | [MixtureTest](GKResearchLab/MixtureTest.lean) | A general polynomial rejection test, the exact 10% example, continuous-spectrum positivity and a correlation inequality |
| Can two positive templates be separated with unknown gain? | [ShapeTest](GKResearchLab/ShapeTest.lean) | An exact pairwise test for confusion, one-observation impossibility and two-time witnesses |
| How is finite graph relaxation controlled by resistance? | [EntropyMixing](GKResearchLab/EntropyMixing.lean) | A network estimate and entropy-decay bounds at every finite gasket level under two specified clocks |
| How do we restore changes lost in a singular clock? | [GapRecovery](GKResearchLab/GapRecovery.lean) | An exact mixed fundamental theorem for the Cantor set, summability criteria and finite measurement bounds |
| Can critical growth still have a finite integral? | [CriticalGrowth](GKResearchLab/CriticalGrowth.lean) | A sufficient logarithmic criterion for positive scalar envelopes, including improper integrability |
| How do measurement errors affect an estimated slope? | [GKResearchBridges](GKResearchBridges.lean) | A sharp least-squares perturbation bound, with estimates for dissipation and elasticity |
| Does regular ball growth force a limit for normalized connecting length? | [GKLogMetric](GKLogMetric.lean) and [TreeCost](GKResearchLab/TreeCost.lean) | An explicit metric on the interval and a proof that the normalized minimum length has no almost sure limit for independent uniform points |

### Follow the spacing proof

1. [GKLogMetric](GKLogMetric.lean) bounds ball mass by constant multiples of the
   squared radius. The expected scores separate along two sequences of sample
   sizes. A uniform bound on scores rules out almost sure convergence under the
   stated marginal assumptions.
2. [OrderLaw](GKResearchLab/OrderLaw.lean) sorts a uniform row. For an internal
   gap, [GapVolume](GKResearchLab/GapVolume.lean) computes the probability that
   one minus the gap is below or equal to a given threshold.
3. [GapCDF](GKResearchLab/GapCDF.lean) identifies this distribution from its
   probabilities on half-lines. [SortedGaps](GKResearchLab/SortedGaps.lean)
   uses only individual gap distributions. [UniformScore](GKResearchLab/UniformScore.lean)
   applies the result to successive prefixes of one independent uniform sequence.
4. [TreeCost](GKResearchLab/TreeCost.lean) proves that joining consecutive points
   in sorted order attains the least cost. In `GapVolume.iid_minLength` no
   proposed limit works on a set of probability one. The theorem leaves open
   the probability of convergence on a smaller set.

The related calculi are under [GKRelatives/](GKRelatives); [GKRelativesGuide.md](GKRelativesGuide.md)
is the guide written for them (a historical document from the Lean 4.19 release).

## Build and check

From the repository root:

```sh
lake exe cache get
lake build GrossmanKatz
lake env lean parts/gk/Audit.lean
lake env lean parts/gk/Examples.lean
```

Import `GrossmanKatz` for the core calculus, `GKRelatives` for the related calculi, or
`GKResearchLab` for the research modules, including both the core and the relatives.
[The declaration index](docs/LabAll.tsv) gives a source location for each listed
public declaration. `Audit.lean` checks each row against the compiled environment.

The index records 1,437 named theorems and lemmas and 435 other entries.
The line is the one-based line of the name. The audit checks the module,
source line and declaration kind. It treats lemma and theorem as the same
kind and uses Lean's reducibility hint to recognize abbreviations.
The audit also checks the
reverse direction for public declarations with a source location, skipping
compiler internals, private names, constructors, projections, instances
and four generated helpers listed in `Audit.lean`. Safe private helpers and instances remain in the axiom check. The audit
rejects project axioms and dependencies outside `propext`, `Classical.choice`
and `Quot.sound`. See the command output for counts from the current build.

The 4.28 port changed proofs, imports and seven statements. The seven statement edits are
explicit-argument changes forced by Mathlib: `NormedSpace.exp R x` became `NormedSpace.exp x` in
six `GKRelatives.Volterra` theorems (Mathlib dropped the field argument; `NormedSpace.exp_eq_tsum`
gives the same series), and `StieltjesFunction` became `StieltjesFunction R` in
`GKRelatives.Staircase` (the structure now takes its domain).
