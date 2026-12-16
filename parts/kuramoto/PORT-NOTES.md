# Kuramoto package: port notes (Lean 4.19 to 4.28)

Source: the audited 4.19 build at
D:\Projects\metacalculus-audit-runs\20261215-kuramoto-build\pkg (Kur/*.lean, Kur.lean,
Audit.lean, SourceReview.lean). Target: Lean v4.28.0, Mathlib v4.28.0, library `Kuramoto`
(srcDir parts/kuramoto, roots Kur and SourceReview, not a default target).

Build: `lake build Kuramoto`. Axiom check: `lake env lean parts/kuramoto/Audit.lean`.

## Imports

The 4.19 package shipped its own copies of GKLogMetric, CrossMath.Rigidity and
Synergetics.FourierPacking. Those modules keep the same names here and resolve to the
existing 4.28 ports in parts/gk, parts/crossmath and parts/synergetics. Compared with the
bundled copies, FourierPacking is identical; GKLogMetric and CrossMath.Rigidity differ only
in one proof line each (`field_simp` then `ring` became `field_simp <;> ring`) and in one
extra Mathlib import in GKLogMetric. No statement differs. No existing file was edited.

## Changes against the 4.19 source

No theorem statement and no definition changed. Five proof lines changed, all forced by
4.28 behaviour:

- Kur/Population.lean, err_zero: `field_simp` now leaves `n * (1 - 1) = 0`; added `ring`.
- Kur/Exclude.lean, screen (line 68) and exclusion (line 84): `by field_simp; ring` became
  `by field_simp`, because 4.28 `field_simp` closes these goals and `ring` then fails
  with "No goals".
- Kur/Shear.lean, stationary (line 16): Mathlib renamed the pointwise sum rule.
  Old: `HasDerivAt.sum (fun i _ => HasDerivAt.sum (fun j _ => ?_))`.
  New: `HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => ?_))`.
  In 4.28 `HasDerivAt.sum` is about a sum of functions and `HasDerivAt.fun_sum` is the
  old pointwise form.

The ported .lean files keep the unicode notation of the source so they can be diffed
line by line against the audited 4.19 files and so notation is not rewritten (lane rule
of 2026-12-16: ported files keep their Unicode, everything authored here is ASCII). This
notes file and REFERENCES.md are ASCII. Citations: REFERENCES.md.

Statement check: the printed signatures of original, exclusion, logExclusion,
exactSquare, budget, sync692, sync686, sync712, sync708, remaining and the printed
definitions of Around, Quarters, Dense, Sync and energy are identical under 4.28 to the
4.19 audit output (whitespace normalised). The q-grid screen is Kur.screen
(W A < 0.683877 n^2 + imbalance^2 + 24 n cost) with its corollary Kur.exclusion; its
source text is unchanged.

Theorem count: the 4.19 audit counted 172 theorems in the Kur namespace, this build
counts 174. All 143 source theorems are present (16 names occur twice, once in Kur and
once in Kur.Fine); the rest are compiler-generated equation lemmas (eq_1, eq_2,
eq_def), whose number depends on the Lean version.

## Scope

These are conditional, near-square local results, not a global threshold. All four sync
theorems assume symmetric weights in [0, 1]. sync712 and sync708 say a local minimum of
the energy within a max-norm box of 5e-3 or 5e-5 rad (centered offsets) around a
quarter-turn configuration is synchronous when every row sum is at least 0.712 n or
0.708 n. sync692 and sync686 lower the density to 0.692 and 0.686 only under the extra
hypothesis that, for every node, at most 0.255 n nodes share its quarter and at least
0.245 n sit at the opposite quarter. The screen excludes stable equally spaced q-grid
states (q at least 2, q not 4) above 0.683877 plus population and error terms. The published state of the art is
0.6929077 <= mu_c <= 0.717 (O'Keeffe, arXiv 2610.21271 and 2611.40684); nothing here
moves either bound. The 0.6838758 twisted-state value the screen sits just above is due to
Yoneda, Tatsukawa and Teramae. The Hessian test vector exp(i a_j)(1 + 1.4 i u_j) used in
the local tests is the Lepsveridze-Zhang test function (arXiv 2608.20010).
