# gcc-lean-lab: Generator Coordinate Calculus, kernel-checked

This repository does not prove that phi governs physics. It proves that
generated calculi are transported coordinate structures, and gives checked
instruments for choosing coordinates where systems simplify.

The doctrine, machine-checked: pick a chart; transport the structure; prove
what is invariant; search empirically for the chart that compresses the
phenomenon. Anything that depends on the specific generator is convention;
only conjugation-invariants are content.

## Contents

| File | What it is | How to check |
|---|---|---|
| `GCC_CanonicalCore.lean` | Zero-imports core: transport, razor, discrete FTC, straight-line iff, mean invariance, Pareto soundness + incompleteness witness. | `lean GCC_CanonicalCore.lean` (Lean >= 4.7.0; checked on 4.28.0) |
| `GccLeanLab/Capstone.lean` | Mathlib laboratory: charts as `Equiv`, log/logit chart instruments, flows, analytic log-rate theorems. | `lake build` |
| `GccLeanLab/Tests.lean` | ~45 witness examples: kernel-checked concrete instantiations of every section. | `lake build` |
| `docs/THEOREM_MAP.md` | Every theorem -> file -> meaning -> toolkit concept. | grep-verified |
| `docs/` | Verbatim transcripts of the three-model relay that produced this, responses to the first build log, retired artifacts. | - |

## Libraries

Besides the core above, the repository holds four Lean libraries, each a default build target with its own README:

| Library | Source | Modules | What it is |
|---|---|---|---|
| `GrossmanKatz` | [parts/gk](parts/gk) | 55 | Grossman and Katz's generated (non-Newtonian) calculi: generated arithmetic, derivatives, integrals and their fundamental theorems, weighted and meta-calculus, means, least squares, transport under re-encoding, plus related calculi (Jackson, Hilger, Volterra product integral, Maslov dequantization, fractional integrals, Cantor staircase). |
| `Synergetics` | [parts/synergetics](parts/synergetics) | 156 | Checks of selected mathematical claims from Buckminster Fuller's *Synergetics* 1 and 2 and *A Fuller Explanation*, with related geometry. [ledger/status.tsv](parts/synergetics/ledger/status.tsv) records each claim's status; most ledger entries are not mapped to a Lean result. |
| `CrossMath` | [parts/crossmath](parts/crossmath) | 59 | A cross-field collection connecting the two parts above to other areas (Maslov limits, rigidity, Conway games, Laws of Form, Clifford algebra, creative telescoping, de Branges spaces, Rule 110), plus finite certificates in `Observations`. |
| `Connections` | [parts/connections](parts/connections) | 6 | Theorems that join the other parts: the exact chart for a scalar autonomous equation, its standard instances, and bridges between the parts. |

The books are cited, not reproduced; the claim is always the Lean statement. The code was written with AI assistance, and the Lean kernel check is the evidence. An axiom audit that imports all 276 library modules of these four libraries walked 12,726 declarations and found only `propext`, `Classical.choice` and `Quot.sound`. Each part's own audit and examples run with `lake env lean parts/<part>/Audit.lean` and `lake env lean parts/<part>/Examples.lean` (GrossmanKatz, Synergetics and CrossMath).

## Pinned versions

- Lean `4.28.0` (`lean-toolchain`)
- Mathlib `v4.28.0` (`lakefile.toml`)

## Build

```bash
# All five libraries (first build downloads the Mathlib cache;
# a clean build of everything took about 70 minutes on one thread)
lake exe cache get
lake build

# One library at a time
lake build GrossmanKatz   # or Synergetics, CrossMath, Connections, GccLeanLab

# Zero-imports core, instant verdict
lean GCC_CanonicalCore.lean
```

## Relationship to the meta-calculus toolkit

This repo is the formal spec layer for
`meta-calculus-toolkit` (Grossman-Katz / Czachor generated calculi in
production Python). The transported arithmetic here is Czachor's generated
arithmetic (Eq. 18, *Relativity of Arithmetic*, 2016); `gFTC` is the
discrete meta-calculus FTC (Grossman 1981). See `docs/THEOREM_MAP.md` for
the full concept map, and the toolkit's `CITATION_INDEX.md` for the
code-side equation index.

## Release

`v0.1.0-gcc-razor`: first kernel-checked release: transport, razor,
discrete FTC, quasi-mean invariance, Pareto soundness, log/logit chart lab,
and witness suite.
