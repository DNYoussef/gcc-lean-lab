# Kuramoto: references and prior art

The original comparisons came from sections 2 to 5 of KURAMOTO-PRIOR-ART.md,
dated 2026-12-16. The source notes below clarify the hypotheses and conventions.
The original search used arXiv abstracts and full texts where available. Entries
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
mu-hat = (delta + 1)/n. Lepsveridze and Zhang call this connectivity. O'Keeffe
uses it in the hypotheses of the upper bounds in entries 2 and 3. For n >= 2,
mu-hat >= mu = delta/(n - 1). Both conventions have the same large-n limit
whenever one converges. Following O'Keeffe, use mu for the thresholds on simple
graphs. The static threshold mu_c is the infimum of cutoffs c such that every
graph with mu >= c has only synchronized local minima. The dynamical threshold
mu_g requires convergence to synchrony from almost every initial condition.
Thus mu_c <= mu_g. The Lean theorems also allow real weights in [0, 1].

## Current interval (unrefereed preprints)

1. K. P. O'Keeffe, "Beyond 11/16: dense Kuramoto networks that resist synchrony",
   [arXiv:2610.21271v2](https://arxiv.org/pdf/2610.21271v2#page=2) (v1 15 Oct 2026,
   v2 30 Nov 2026), unrefereed preprint. Theorem 1 (p. 2) gives simple graphs
   with non-synchronous split states S7(s) near the square. These are strict local
   minima modulo common rotation (p. 1, footnote 1). Connectivity approaches
   `mu0 = (4 + 2q*)/(7 + q*)`, about 0.6929077064, so mu_c >= 0.6929077.
   The paper conjectures in (13) that mu_c = mu0.
   In the limit of Table II (p. 5) as q approaches `q*`, the three split corners
   each have fraction `2/(7 + q*)` of the nodes, about 0.261. The fourth has
   about 0.216. These populations violate the balance hypothesis of `sync692`
   and `sync686`. Both theorems also require small centered offsets (see entry
   12). The densities in `sync708` and `sync712` exceed mu0.
2. K. P. O'Keeffe, "Below 3/4: the critical connectivity of Kuramoto networks is at most
   0.717", [arXiv:2611.40684v1](https://arxiv.org/pdf/2611.40684v1) (30 Nov 2026),
   unrefereed preprint. Theorem 1 (p. 1) states that on simple graphs, mu-hat >=
   0.717 implies every local minimum is synchronized. Equation (3) gives
   0.6929077 <= mu_c <= 0.717 (preprint bounds). Far region by 310 exact rational
   certificates on the fourth-harmonic measure D4 (D4 >= 4.9e-6), near region by a trial
   rotation and 6486 boxes, exact square states by a cubic calculation. Not formalized.
   Relation: different hypotheses. For simple graphs in O'Keeffe's setting (augmented
   connectivity), this theorem gives the conclusions of `sync712` and `sync708` at
   densities of 0.717 and above. Our theorems also cover symmetric real weights in [0, 1],
   which 2611 does not, and they are conditional local exclusions at lower densities
   (0.712, 0.708) for states in a max-norm box of centered offsets around a quarter-turn
   configuration. For offsets u, (5) gives D4 = 1 - |mean(exp(4 i u))|^2.
   Comparing those unit vectors with 1 gives D4 <= mean(|exp(4 i u) - 1|^2)
   <= 16 mean(u^2). Thus D4 <= 4e-8 in the 5e-5 box, which lies in the square
   or near region of Figure 4. The 5e-3 box also reaches the far region. Equal groups
   at offsets +0.005 and -0.005 give D4 = sin(0.02)^2, about 0.0004.
   Small D4 also allows a few large offsets outside either box.
   Lemma 1 (p. 8) credits Lepsveridze and Zhang for the square case on simple
   graphs. At a square local minimum, every edge joins equal phases modulo a full turn.
   Lean's `exactSquare` gives this for each positive entry of a matrix in `UnitBox`,
   with no symmetry or density hypothesis. It uses a trace test and a group shift.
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
   synchronizing", [arXiv:2608.20010v1](https://arxiv.org/pdf/2608.20010v1)
   (20 Aug 2026), unrefereed preprint. The original entry was partly SUMMARY.
   Theorem 1 (p. 2) uses (delta + 1)/n and gives the upper bound 3/4 - eta for
   some eta > 0. Their bulk test function (14), p. 9, is F(v) = i^j (1 + i t_v).
   After a common rotation, setting t_v = 1.4 u_v gives the test vector used
   in `budget` and the local sync proofs. Lemma 11 (pp. 15-16) rules out edges
   between distinct corners at a square local minimum on a simple graph. The
   proof uses a cubic perturbation. See entry 2 for the weighted Lean statement.

## Lower-bound constructions

9. SECONDHAND. Canale and Monzon, Chaos 25 (2015) 023106. Lexicographic products, 0.6818.
   Not opened; from 2611.40684 Table 1 only. Relation: background only.
10. R. Yoneda, T. Tatsukawa, J. Teramae, "The lower bound of the network connectivity
    guaranteeing in-phase synchronization", doi:10.1063/5.0054271,
    [arXiv:2104.05954v2](https://arxiv.org/pdf/2104.05954v2#page=6) (2021).
    Theorem 2, (43)-(44), gives the supremum for twisted states on circulants.
    The m-twist on 19m nodes uses 19 equally populated phases. The limiting
    connectivity is about 0.6838758 (0.6838758207 in the original calculation).
    In 2021 they left open whether non-circulant networks could do better.
    For n > 0 and weights in [0, 1], assign each phase to any point of a rotated
    q-grid (q >= 2, q != 4). Under the Hessian condition `Stable A theta`, `screen`
    bounds the total weight W A. At a local minimum, `exclusion` gives
    `mu < 0.683877 + (imbalance/n)^2 + 24 cost/n` for any `Dense A mu`.
    Here imbalance sums the absolute deviations from n/q, and cost sums the chord
    distances to the assigned points. When both errors vanish, the bound
    reduces to mu < 0.683877. The phase populations and spacings of Canale's
    limiting configuration and S7 fail this joint test. The estimate still
    applies with its error terms.
    The original report estimated 0.683876176 from the balanced, zero-error q = 19
    certificate, about 3.6e-7 above the value of Yoneda, Tatsukawa and Teramae.
    Both `screen` and `exclusion` use 0.683877. These bounds leave mu_c unchanged.
11. A. Townsend, M. Stillman, S. H. Strogatz, "Dense networks that do not synchronize and
    sparse ones that do", Chaos 30 (2020) 083142, arXiv:1906.10627. Twinning a stable
    1-twist on a circulant, 0.6828. Relation: background only.
12. E. A. Canale, "From weighted to unweighted graphs in Synchronizing Graph Theory",
    [arXiv:2209.06362v3](https://arxiv.org/pdf/2209.06362v3#page=15) (2022).
    Theorem 2 (p. 15) gives connectivity tending to 11/16 = 0.6875. The eight
    equal clusters form two squares. The balance equation on p. 12 gives
    (a - d) tan(alpha) = c. For the weights in Theorem 2, a = c = k and
    d/k tends to 1/2, so the relative angle beta = pi/2 - alpha tends to
    arctan(1/2), about 0.4636 rad.
    Pairing nearby clusters gives n/4 nodes per quarter, meeting the population
    condition. The centered offsets tend to about +/-0.232 rad, far outside both
    boxes. Thus the family poses no contradiction to `sync686` even at densities
    above 0.686. Comparing with a regular eight-point grid in `screen` requires
    a nonzero displacement term.

## Summary of relations

- `screen` and `exclusion` compare phases to a regular grid with population and
  displacement errors (entry 10). `original` and `logExclusion` use angular and
  log-periodic errors respectively. The 2026-12-16 search found no such
  grid bounds in the sources consulted.
- `exactSquare` uses a different proof of the simple-graph conclusion in entries
  2 and 8, and allows real weights in [0, 1] without assuming symmetry.
- All four sync results concern local minima with symmetric weights in [0, 1].
  The offsets from a quarter-turn configuration sum to zero. `sync712` requires
  absolute offsets at most 0.005 rad and density at least 0.712. `sync708` requires
  absolute offsets at most 0.00005 rad and density at least 0.708. For simple graphs
  at augmented connectivity 0.717 or higher, entry 2 implies both conclusions.
- `sync692` requires the 0.005 rad box and density at least 0.692. `sync686`
  requires the 0.00005 rad box and density at least 0.686. Both also require
  n > 0 and, for every node, at most 0.255 n nodes in its reference quarter and
  at least 0.245 n in the opposite quarter. See entries 1 and 12.
- All four sync theorems are conditional local results. They leave both reported preprint
  bounds on mu_c, 0.6929077 and 0.717, where they stand.
