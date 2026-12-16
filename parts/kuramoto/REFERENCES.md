# Kuramoto: references and prior art

The published results this package touches, among those consulted, with how the Lean
statement relates to each. Provenance: every entry was taken from the prior-art report
KURAMOTO-PRIOR-ART.md dated 2026-12-16 (sections 2 to 5). A research agent opened each paper
on arxiv.org (abs page and HTML full text); I did not re-read the papers myself. Entries
marked SECONDHAND were not opened at source at all: they come from Table 1 of O'Keeffe
2611.40684, so only surnames are given. Entries marked partly SUMMARY rest in part on a
fetch tool's summary of a truncated page rather than on verbatim text. Novelty statements
below are findings of that limited literature review (one targeted search plus the papers
listed); "not stated in the sources consulted" means exactly that, not that a result is
absent from the literature. No search for prior formalizations of Kuramoto results was run.

## Setting and conventions

Identical Kuramoto oscillators, coupling weights A i j in [0, 1] (`UnitBox`), energy
sum_i sum_j A i j (1 - cos(theta_i - theta_j)) (`energy`). The sync theorems also assume
symmetric weights. `Dense A mu` says every row sum, diagonal included, is at least mu n.
For a simple graph with ones on the diagonal this is the augmented connectivity
mu-hat = (delta + 1)/n used by Lepsveridze-Zhang and by O'Keeffe 2611.40684 and 2612.02130;
others use mu = delta/(n - 1). mu-hat >= mu, and the two agree asymptotically. The Lean
theorems allow real weights, a wider class than the simple graphs of the papers below. The
critical connectivity mu_c is the infimum of mu such that every graph at or above it has no
local minimum of the energy other than synchrony (static); the dynamical threshold mu_g asks
that almost every initial condition synchronize, and mu_c <= mu_g.

## Current interval (unrefereed preprints)

1. K. P. O'Keeffe, "Beyond 11/16: dense Kuramoto networks that resist synchrony",
   arXiv:2610.21271 (v1 15 Oct 2026, v2 30 Nov 2026), unrefereed preprint. Theorem 1:
   stable non-synchronous states (split states S7(s), strict local minima near the exact
   square) with connectivity tending to mu0 = (4 + 2q*)/(7 + q*) = 0.6929077064, so
   mu_c >= 0.6929077 (preprint bound). Conjecture: mu_c = mu0.
   Relation: consistency check, no overlap in claims. The S7 corner populations (about
   0.261 and 0.216 of n) lie outside the [0.245, 0.255] balance hypothesis of `sync692` and
   `sync686`, whose thresholds sit below mu0; those two theorems hold only because of that
   hypothesis. `sync708` and `sync712` sit above mu0.
2. K. P. O'Keeffe, "Below 3/4: the critical connectivity of Kuramoto networks is at most
   0.717", arXiv:2611.40684 (v1 30 Nov 2026), unrefereed preprint. Theorem 1: for simple
   graphs, mu-hat >= 0.717 implies every local minimum is synchronized; eq. (3) states
   0.6929077 <= mu_c <= 0.717 (preprint bounds). Far region by 310 exact rational
   certificates on the fourth-harmonic measure D4 (D4 >= 4.9e-6), near region by a trial
   rotation and 6486 boxes, exact square states by a cubic calculation. Not formalized.
   Relation: different hypotheses. For simple graphs in O'Keeffe's setting (augmented
   connectivity), this theorem gives the conclusions of `sync712` and `sync708` at
   densities of 0.717 and above. Our theorems also cover symmetric real weights in [0, 1],
   which 2611 does not, and they are conditional local exclusions at lower densities
   (0.712, 0.708) for states in a max-norm box of centered offsets around a quarter-turn
   configuration. Only the 5e-5 box lies inside 2611's near region (for small centered
   offsets D4 is about 16 mean(u^2), at most about 4e-8); the 5e-3 box does not (offsets
   split equally between +0.005 and -0.005 give D4 about 0.0004, above 4.9e-6). The near
   region also holds states with a few large offsets, which neither box contains.
   `exactSquare` is KNOWN (2611 proves the square case by hand); ours is a different
   argument (trace test plus group shift), formalized.
3. K. P. O'Keeffe, "Below 3/4: Kuramoto networks with connectivity 0.717 are globally
   synchronizing", arXiv:2612.02130 (v1 1 Dec 2026), unrefereed preprint. mu-hat >= 0.717
   implies almost every initial condition synchronizes, so mu_g <= 0.717, eq. (4). States
   that no part of the proof is formalized, and that AI agents did much of the work.
   Relation: none of our theorems is about dynamics; cited for the current interval
   0.6929077 <= mu_c <= mu_g <= 0.717.

## Earlier upper bounds

4. R. Taylor, "There are no non-zero stable fixed points for dense networks in the
   homogeneous Kuramoto model", J. Phys. A 45 (2012) 055102, arXiv:1109.4451. Upper bound
   0.9395 (abstract: "node degrees at least 0.9395(n-1)"); later papers cite it as 0.9375.
   Relation: background only.
5. S. Ling, R. Xu, A. S. Bandeira, "On the landscape of synchronization networks: a
   perspective from nonconvex optimization", SIAM J. Optim. 29 (2019) 1879,
   arXiv:1809.11083 (venue per 2611 Table 1). Upper bound (3 - sqrt 2)/2 = 0.7929.
   Relation: background only.
6. SECONDHAND. Lu and Steinerberger, Nonlinearity 33 (2020) 5905. Upper bound 0.7889.
   Not opened; from 2611.40684 Table 1 only. Relation: background only.
7. M. Kassabov, S. H. Strogatz, A. Townsend, "Sufficiently dense Kuramoto networks are
   globally synchronizing", Chaos 31 (2021) 073135, doi:10.1063/5.0057659, arXiv:2105.11406.
   Upper bound mu_c <= 0.75, described there as the best bound a purely linear stability
   analysis can give. Last refereed upper bound.
   Relation: background only. KST is not the source of the 0.6838758 value; see entry 10.
8. S. Lepsveridze, S. Zhang, "Graphs with connectivity 3/4 - epsilon are globally
   synchronizing", arXiv:2608.20010 (v1 20 Aug 2026), unrefereed preprint, partly SUMMARY.
   Upper bound 3/4 - eta with eta > 0 not made explicit; uses (delta + 1)/n; second-order
   test function F(v) = i^j (1 + i t_v); exact four-cluster case by cubic perturbation.
   Relation: the Hessian test vector exp(i a_j)(1 + 1.4 i u_j) used in this package's local
   tests (`budget`, `sync692`, `sync686`, `sync708`, `sync712`) is their test function with
   t_v = 1.4 u_v. Credit for the test vector belongs to them. `exactSquare` is also KNOWN
   from here (cubic-order perturbation).

## Lower-bound constructions

9. SECONDHAND. Canale and Monzon, Chaos 25 (2015) 023106. Lexicographic products, 0.6818.
   Not opened; from 2611.40684 Table 1 only. Relation: background only.
10. R. Yoneda, T. Tatsukawa, J. Teramae, "The lower bound of the network connectivity
    guaranteeing in-phase synchronization", doi:10.1063/5.0054271, arXiv:2104.05954 (2021).
    m-twisted states on circulants with (N, p) = (19m, m), an equally populated 19-point
    phase grid; supremum 0.6838758 (eq. 43-44; the research agent recomputed
    0.6838758207); optimal over twisted states on circulants. They list as open whether
    non-circulant networks do better.
    Relation: a complementary upper bound for a restricted class. `screen` bounds the total
    weight W A of an equally spaced q-grid labelling (q >= 2, q != 4) under the Hessian
    stability condition `Stable A theta`; `exclusion` bounds the minimum row density mu
    for local minima. Both allow population imbalance and displacement errors, and the Lean
    statements use the constant 0.683877. Separately, the prior-art report gives
    0.683876176 as an estimate from the balanced, zero-error q = 19 certificate, about
    3.6e-7 above their value; that number is not a Lean statement. A converse of this kind
    is not stated in the sources consulted. It does not move mu_c, because the record
    families (Canale 2022, O'Keeffe S7) are not grids. The 0.6838758 value is credited to
    Yoneda, Tatsukawa and Teramae.
11. A. Townsend, M. Stillman, S. H. Strogatz, "Dense networks that do not synchronize and
    sparse ones that do", Chaos 30 (2020) 083142, arXiv:1906.10627. Twinning a stable
    1-twist on a circulant, 0.6828. Relation: background only.
12. E. A. Canale, "From weighted to unweighted graphs in Synchronizing Graph Theory",
    arXiv:2209.06362 (2022). Eight equal clusters on two squares rotated by
    arctan(1/2) = 0.4636 rad; limit 11/16 = 0.6875.
    Relation: consistency check. Not an equally spaced grid, so `screen` does not apply;
    centered offsets about 0.232 rad lie far outside the 5e-3 and 5e-5 rad boxes, which is
    why it does not contradict `sync686` (0.686 < 0.6875).

## Summary of relations

- `screen`, `exclusion`, `original`, `logExclusion`: a complementary upper bound for
  equally spaced grid states, beside Yoneda-Tatsukawa-Teramae; not stated in the sources
  consulted; narrow.
- `exactSquare`: known (Lepsveridze-Zhang, O'Keeffe 2611); different argument, formalized.
- `sync712`, `sync708`: conditional local exclusions at densities below 0.717, for symmetric
  real weights; for simple graphs at 0.717 and above, O'Keeffe 2611 already gives them.
- `sync692`, `sync686`: conditional on the population balance hypothesis; below the
  preprint lower bound 0.6929077, consistent with every family checked above; not stated
  in the sources consulted.
- All four sync theorems are conditional local results. They leave both reported preprint
  bounds on mu_c, 0.6929077 and 0.717, where they stand.
