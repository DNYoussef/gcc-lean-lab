import Kur.Frontier

/-!
# Kuramoto package: references

Identical Kuramoto oscillators on a weighted graph; `energy A theta` is
sum_i sum_j A i j (1 - cos (theta i - theta j)). For a symmetric matrix
this counts each unordered pair twice. The 2026 preprints are unrefereed.
See parts/kuramoto/REFERENCES.md for comparisons with the Lean results.

Model and energy landscape.
* F. A. Rodrigues, T. K. D. M. Peron, P. Ji, J. Kurths, "The Kuramoto model in
  complex networks", Physics Reports 610 (2016) 1-98, arXiv:1511.07139.
* S. Ling, R. Xu, A. S. Bandeira, "On the Landscape of Synchronization
  Networks: A Perspective from Nonconvex Optimization", arXiv:1809.11083.

Critical connectivity for simple undirected graphs with unit edge weights.
For n >= 2 and minimum degree delta, write mu = delta/(n-1). Following
O'Keeffe (arXiv:2611.40684, p. 1, after (2)), mu_c is the infimum of the
cutoffs c such that every such graph with mu >= c has only synchronized
local minima of the energy. Synchronization means all phases agree modulo
a full turn.

Counting each vertex as its own neighbor gives the augmented value
(delta+1)/n, which is at least mu. Lepsveridze and Zhang call this value
connectivity (p. 1, footnote 2). With a unit diagonal it is also the
minimum row sum divided by n in `Dense`. The graph bounds below do not
automatically extend to general weighted matrices.

Upper bounds on the static critical connectivity mu_c.
* R. Taylor, "There are no non-zero Stable Fixed Points for dense networks in
  the homogeneous Kuramoto model", arXiv:1109.4451,
  doi:10.1088/1751-8113/45/5/055102 (degrees at least 0.9395(n-1)).
* M. Kassabov, S. H. Strogatz, A. Townsend, "Sufficiently dense Kuramoto
  networks are globally synchronizing", arXiv:2105.11406,
  doi:10.1063/5.0057659 (mu_c <= 0.75).
* S. Lepsveridze, S. Zhang, "Graphs with connectivity 3/4 - epsilon are
  globally synchronizing", arXiv:2608.20010 (2026).
* K. P. O'Keeffe, "Below 3/4: the critical connectivity of Kuramoto networks
  is at most 0.717", arXiv:2611.40684 (2026), Theorem 1, p. 1
  (only synchronized local minima if (delta+1)/n >= 0.717).

Upper bound on the dynamical threshold.
* K. P. O'Keeffe, "Below 3/4: Kuramoto networks with connectivity 0.717 are
  globally synchronizing", arXiv:2612.02130 (2026), Theorem 1, p. 2.
  At augmented degree (delta+1)/n >= 0.717, almost every initial condition
  by volume on the phase torus converges to synchrony. The common upper
  bound does not establish equality of the static and dynamical thresholds.

Lower-bound constructions.
* A. Townsend, M. Stillman, S. H. Strogatz, "Dense networks that do not
  synchronize and sparse ones that do", arXiv:1906.10627 (0.6828).
* R. Yoneda, T. Tatsukawa, J. Teramae, "The lower bound of the network
  connectivity guaranteeing in-phase synchronization", arXiv:2104.05954,
  doi:10.1063/5.0054271 (twisted states on circulant networks).
* E. A. Canale, "From weighted to unweighted graphs in Synchronizing Graph
  Theory", arXiv:2209.06362, Theorem 2, p. 15 (11/16).
* K. P. O'Keeffe, "Beyond 11/16: dense Kuramoto networks that resist
  synchrony", arXiv:2610.21271 (2026; mu_c >= 0.6929077...).

No search for earlier formalizations of these results was run.
-/
