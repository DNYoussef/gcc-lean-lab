# Synergetics in Lean 4

**0.5.0 . Lean 4.28.0 . Mathlib v4.28.0 . part of gcc-lean-lab (`lean_lib Synergetics`, source in `parts/synergetics`)**

Lean 4 checks of mathematical statements extracted from R. Buckminster Fuller, Synergetics 1
and 2 (1975, 1979), with related geometry (Coxeter reflection groups, rigidity, FCC and E8
packing and kissing numbers, foams, origami, rational trigonometry, gyrovector spaces). The
project formalizes selected claims from these books and from *A Fuller Explanation* (197 of the
ledger entries, ids starting `explainer`).
[ledger/status.tsv](ledger/status.tsv) records each ledger entry's claim identifier, its source
location (paragraph or section number where available; some entries have a chapter only or
none), status and theorem names; [ledger/targets.tsv](ledger/targets.tsv) gives the scope of
each mapped result. Of the 1,331 entries in status.tsv, 1,242 are Unmapped (no determination
here); the other 89 are Scoped 27, Partial 25, Proved 11, Counterexample 9, Correction 6,
Conditional 5, Hypothesis 3, Clarified 2 and Definition 1, so a mapped entry is not always a
full proof of the claim as stated. No book text is included. Two global packing-density results (FCC and E8
optimality) are external and are not proved here. The code was written with AI assistance; the
Lean kernel check is the evidence.

[Results and proofs](RESULTS.md) . [Theorem index](ledger/Theorems.tsv) . [Examples](Examples.lean)

The main result is a family of nonisomorphic two-vacancy graphs with identical global walk
histories through $4m$ at every $m\ge7$. The first difference occurs exactly at
$\lfloor(9m-5)/2\rfloor$. For the reflection-comparable class, $4m$ is the exact worst-case
depth. The full revised pair threshold and the unrestricted ordinary single-site terminal-count
conjecture are open in this development. `Synergetics.Vacancy.joint_reduction` specifies three
remaining obligations.

`Fuller/Counts.lean` and `Fuller/Volumes.lean` (namespace `Fuller`) are a separate first pass of
counts and volumes from the same reading. Some of their facts repeat results under
`Synergetics.Shells` and `Synergetics.FCCShell` in another encoding.

## Build and check

From the repository root:

```sh
lake exe cache get
lake build Synergetics
lake env lean parts/synergetics/Audit.lean
lake env lean parts/synergetics/Examples.lean
```

Measured on the Lean 4.28 build (clean `lake build` of the repository, exit 0): `Audit.lean`
checked 4,987 theorem declarations across 152 modules (150 `Synergetics` modules that contain
theorems, plus `Fuller.Counts` and `Fuller.Volumes`) and found only `propext`, `Quot.sound` and
`Classical.choice`. All 1,373 names in `ledger/Theorems.tsv` resolve to theorems. Across the 276 library modules in the four new libraries, an axiom audit that imports all of them walked 12,726 safe kernel declarations and found only `propext`, `Classical.choice` and `Quot.sound`. The six standalone `Audit.lean` and `Examples.lean` files of the GrossmanKatz, Synergetics and CrossMath parts are not library modules; each was run separately with `lake env lean` and exited 0.

## Find a proof

All theorem names below follow `Synergetics.`. Import `Synergetics` to use the full project.

| Goal | Module | Entry point |
|---|---|---|
| Site histories and shorter storage | [PartialRecovery](Synergetics/PartialRecovery.lean) | `FCC.compressed_history` |
| Ordinary terminal count | [ScalarInterior](Synergetics/ScalarInterior.lean) and [ScalarWide](Synergetics/ScalarWide.lean) | `FCC.terminal_cube_iff_orbit` and `FCC.sharp_iff_far` |
| Full symmetry group | [ParentGroup](Synergetics/ParentGroup.lean) | `Coxeter.global_signed_unique` |
| Six infinitesimal motions | [ParentRigidity](Synergetics/ParentRigidity.lean) | `Rigidity.Crystal.infinitesimal_rigidity` |
| Two-hole recurrence | [DoubleRenewal](Synergetics/DoubleRenewal.lean) and [DoubleRenewalFar](Synergetics/DoubleRenewalFar.lean) | `Vacancy.pair_history_iff_hit` and `Vacancy.pair_cancellation` |
| Refutation and lower bound | [TwistSharp](Synergetics/TwistSharp.lean) and [TwistExact](Synergetics/TwistExact.lean) | `Vacancy.four_m_fails` and `Vacancy.Twist.seven` |
| Sharp reflection comparison | [WaveReflectionSharp](Synergetics/WaveReflectionSharp.lean) | `Vacancy.Wave.detects_chains_iff` |
| Combined geometric and graph tests | [JointRecovery](Synergetics/JointRecovery.lean) | `Vacancy.axial_identification` and `Vacancy.twist_obstruction` |
| Coordinate-based alternative | [PairEncoding](Synergetics/PairEncoding.lean) | `Vacancy.Probe.unordered_iff_orbit` |
| Both open questions | [GraphQuestions](Synergetics/GraphQuestions.lean) | `Vacancy.joint_reduction` |
| Measured densities and global lower bounds | [PackingMeasured](Synergetics/PackingMeasured.lean) | `Packing.Global.fcc_value` and `Packing.Global.e8_value` |
| Conditional upper bounds for general centers | [PackingLimitSpectral](Synergetics/PackingLimitSpectral.lean) | `Packing.Spectral.density_bound` and `Packing.E8.spectral_bound` |
| Optimization over affine Kelvin cells | [FoamAreaRigidity](Synergetics/FoamAreaRigidity.lean) | `Kelvin.Area.equality_iff_six_edges` |
| Aligned Hat tiling | [HatLocalCount](Synergetics/HatLocalCount.lean) | `Hat.Aligned.Tiling.handedness_bound` |
| Continuous A-module fold | [FoldMotionBoundary](Synergetics/FoldMotionBoundary.lean) | `Origami.Net.Motion.a_module_fold` |
| Higher-dimensional gyrovector laws | [GyroHigherDisk](Synergetics/GyroHigherDisk.lean) and [GyroHigherBoost](Synergetics/GyroHigherBoost.lean) | `GyroHigher.disk_add` and `GyroHigher.boost_composition` |

## Earlier stages

[Fuller geometry](FULLER.md), [earlier graph results](HISTORY.md), [the 0.2.0 review](RESEARCH.md)
and [foundations](FOUNDATIONS.md) are historical snapshots from the Lean 4.19 releases. Their build
instructions and audit figures belong to those releases, and some files they mention (tools,
research notes, external adapters, the full claim ledger) are not in this repository. Use
[the current results](RESULTS.md) for status.

Left out of this repository: `Extended/Scale6` to `Scale11` (large finite tables),
`exports/FCCWalkHistory.lean` (a standalone single-file export of the Walk modules), the
`external/` adapters that import two outside packing projects, the Python and C++ tools, and the
full claim ledger with its quotations.
