import Kur.Frontier

/-!
# Kuramoto package: references

Identical Kuramoto oscillators on a weighted graph; `energy A theta` is
sum_i sum_j A i j (1 - cos (theta i - theta j)). Each entry below was checked
on 2026-12-16 at its arXiv abstract page (and the arXiv PDF where a theorem,
section or equation is named). The 2026 preprints are unrefereed. How each
Lean theorem relates to them: parts/kuramoto/REFERENCES.md.

Model and energy landscape.
* F. A. Rodrigues, T. K. D. M. Peron, P. Ji, J. Kurths, "The Kuramoto model in
  complex networks", Physics Reports 610 (2016) 1-98, arXiv:1511.07139.
* S. Ling, R. Xu, A. S. Bandeira, "On the Landscape of Synchronization
  Networks: A Perspective from Nonconvex Optimization", arXiv:1809.11083.

Upper bounds on the critical connectivity mu_c.
* R. Taylor, "There are no non-zero Stable Fixed Points for dense networks in
  the homogeneous Kuramoto model", arXiv:1109.4451,
  doi:10.1088/1751-8113/45/5/055102 (degrees at least 0.9395(n-1)).
* M. Kassabov, S. H. Strogatz, A. Townsend, "Sufficiently dense Kuramoto
  networks are globally synchronizing", arXiv:2105.11406,
  doi:10.1063/5.0057659 (mu_c <= 0.75).
* S. Lepsveridze, S. Zhang, "Graphs with connectivity 3/4 - epsilon are
  globally synchronizing", arXiv:2608.20010 (2026).
* K. P. O'Keeffe, "Below 3/4: the critical connectivity of Kuramoto networks
  is at most 0.717", arXiv:2611.40684 (2026).

Upper bound on the dynamical threshold.
* K. P. O'Keeffe, "Below 3/4: Kuramoto networks with connectivity 0.717 are
  globally synchronizing", arXiv:2612.02130 (2026; unrefereed preprint
  reporting almost-everywhere synchronization at augmented connectivity
  0.717 and above).

Lower-bound constructions.
* A. Townsend, M. Stillman, S. H. Strogatz, "Dense networks that do not
  synchronize and sparse ones that do", arXiv:1906.10627 (0.6828).
* R. Yoneda, T. Tatsukawa, J. Teramae, "The lower bound of the network
  connectivity guaranteeing in-phase synchronization", arXiv:2104.05954,
  doi:10.1063/5.0054271 (twisted states on circulant networks).
* E. A. Canale, "From weighted to unweighted graphs in Synchronizing Graph
  Theory", arXiv:2209.06362 (11/16, as credited in the abstract of
  arXiv:2610.21271).
* K. P. O'Keeffe, "Beyond 11/16: dense Kuramoto networks that resist
  synchrony", arXiv:2610.21271 (2026; mu_c >= 0.6929077...).

No search for earlier formalizations of these results was run.
-/
