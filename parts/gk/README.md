# Grossman-Katz research lab

**Lean 4.28.0 . Mathlib v4.28.0 . part of gcc-lean-lab (`lean_lib GrossmanKatz`, source in `parts/gk`)**

Lean 4 formalization of the generated (non-Newtonian) calculi of M. Grossman and R. Katz,
Non-Newtonian Calculus (1972), and of the later Grossman and Grossman-Katz monographs (1979,
1980, 1981, 1983), plus related calculi (Jackson, Hilger, Volterra product integral, Maslov
dequantization, fractional integrals, Cantor staircase). It covers generated arithmetic,
derivatives, integrals and their fundamental theorems, weighted and meta-calculus, means, least
squares, and transport under re-encoding. [docs/SourceMap.md](docs/SourceMap.md) maps book
sections to Lean names. The books are cited, not reproduced. The claim is the Lean statement;
prose is commentary. The code was written with AI assistance; the Lean kernel check is the
evidence.

## Read by question

| Question | Source | What it verifies |
|---|---|---|
| Can a positive mixture explain five readings within a specified error? | [MixtureTest](GKResearchLab/MixtureTest.lean) | A general polynomial rejection test, the exact 10% example, continuous-spectrum positivity and a correlation inequality |
| Can two positive templates be separated with unknown gain? | [ShapeTest](GKResearchLab/ShapeTest.lean) | An exact pairwise test for confusion, one-observation impossibility and two-time witnesses |
| How is finite graph relaxation controlled by resistance? | [EntropyMixing](GKResearchLab/EntropyMixing.lean) | A network estimate and entropy-decay bounds at every finite gasket level under two specified clocks |
| How do we restore changes lost in a singular clock? | [GapRecovery](GKResearchLab/GapRecovery.lean) | An exact mixed fundamental theorem for the Cantor set, summability criteria and finite measurement bounds |
| Can critical growth still have a finite integral? | [CriticalGrowth](GKResearchLab/CriticalGrowth.lean) | A sufficient logarithmic criterion for positive scalar envelopes, including improper integrability |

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
`GKResearchLab` for everything in this part. [docs/LabAll.tsv](docs/LabAll.tsv) lists module,
source line, kind and fully qualified name of every indexed public declaration; `Audit.lean`
checks each row against the compiled environment.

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
