# gcc-lean-lab: Generator Coordinate Calculus, kernel-checked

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

Besides the core above, the repository holds five Lean libraries, each a default build target; the first four have their own README:

| Library | Source | Modules | What it is |
|---|---|---|---|
| `GrossmanKatz` | [parts/gk](parts/gk) | 55 | Grossman and Katz's generated (non-Newtonian) calculi: generated arithmetic, derivatives, integrals and their fundamental theorems, weighted and meta-calculus, means, least squares, transport under re-encoding, plus related calculi (Jackson, Hilger, Volterra product integral, Maslov dequantization, fractional integrals, Cantor staircase). |
| `Synergetics` | [parts/synergetics](parts/synergetics) | 156 | Checks of selected mathematical claims from Buckminster Fuller's *Synergetics* 1 and 2 and *A Fuller Explanation*, with related geometry. [ledger/status.tsv](parts/synergetics/ledger/status.tsv) records each claim's status; most ledger entries are not mapped to a Lean result. |
| `CrossMath` | [parts/crossmath](parts/crossmath) | 59 | A cross-field collection connecting the two parts above to other areas (Maslov limits, rigidity, Conway games, Laws of Form, Clifford algebra, creative telescoping, de Branges spaces, Rule 110), plus finite certificates in `Observations`. |
| `Connections` | [parts/connections](parts/connections) | 45 | Theorems that join the other parts: the exact chart for a scalar autonomous equation, its standard instances, and bridges between the parts. Also a set of separate small results added on 2026-12-16, listed in its [README](parts/connections/README.md). |
| `Discovery` | [parts/discovery](parts/discovery) | 32 | Choosing measurements that tell hidden states apart: snapshot and single-pulse experiments on a four-oscillator Kuramoto ring with exact success conditions, calibration invariants of value-slope-curvature jets under unknown gain and time scale, the optimal single-site pulse up to a quarter turn, plus guarantees for wider pulses (`wide_works`), a sharp fault budget for discriminating two positive response profiles under missing and corrupted readings, and its use for a 240-direction contact readout and FCC vacancy detection. Also entropy dissipation (`Discovery.Entropy`): on a finite network with at least two vertices, nonnegative conductances, and a connected graph of positive-conductance edges, the dissipation-to-entropy ratio over normalized experiments with positive entropy has infimum 8/R, with R the resistance diameter; every such experiment has a strictly larger ratio, and a network whose positive-conductance edges do not connect it can reach zero. On every level of the Sierpinski gasket graphs with the renormalized conductances (5/3)^n, the resistance diameter is 2/3 and the sharp infimum is 12 (`Discovery.Gasket`). For the contact and orthogonal unit-conductance graphs of any 240-point unit code in eight dimensions with distinct-pair dot products at most 1/2, the infima are 3248/15 and 53760/107 (`Discovery.Code240`). See [parts/discovery/REFERENCES.md](parts/discovery/REFERENCES.md) for the prior-art search. Bobkov and Tetali give the sharp uniform single-edge bound (J. Theoret. Probab. 2006, Example 3.9). A uniform bound about one-eleventh as large follows from Schlichting and Slowik (Ann. Appl. Probab. 2019) and the standard comparison between log-Sobolev constants. The sources consulted did not state the sharp uniform bound 8/R for general networks or identify it as the infimum over laws. Novelty of the other Discovery results is unassessed here. Build with `lake build Discovery`. |

Two further libraries, `Reconstruction` ([parts/recon](parts/recon)) and `Kuramoto` ([parts/kuramoto](parts/kuramoto), references in [REFERENCES.md](parts/kuramoto/REFERENCES.md)), are not default targets; CI builds and audits both.

The books are cited, not reproduced; the claim is always the Lean statement. The code was written with AI assistance, and the Lean kernel check is the evidence. An axiom audit that imports all 276 library modules of the first four libraries walked 12,726 declarations and found only `propext`, `Classical.choice` and `Quot.sound`. Each part's own audit runs with `lake env lean parts/<part>/Audit.lean` (every library has one, and CI runs them all), and its examples with `lake env lean parts/<part>/Examples.lean` (GrossmanKatz, Synergetics and CrossMath).

## Pinned versions

- Lean `4.28.0` (`lean-toolchain`)
- Mathlib `v4.28.0` (`lakefile.toml`)

## Build

```bash
# All six libraries (first build downloads the Mathlib cache)
lake exe cache get
lake build

# One library at a time
lake build GrossmanKatz   # or Synergetics, CrossMath, Connections, Discovery, GccLeanLab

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
