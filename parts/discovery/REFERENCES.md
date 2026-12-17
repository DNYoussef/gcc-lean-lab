# Discovery: references and prior art

What the literature already contains, checked against the sources on 2026-12-16. Each entry says where in
the source the statement sits and how it relates to the Lean statement here. "Not stated in the sources
consulted" means exactly that; it is not a proof that the result is absent from the literature.

## Entropy dissipation and resistance (`Discovery.Entropy`, `Discovery.Gasket`)

The Lean statement. On a finite network with at least two vertices, nonnegative conductances, and
connectivity through positive-conductance edges, let p be a probability law and u a positive density with
sum_i p_i u_i = 1. Let H = sum_i p_i u_i log u_i, D = sum over edges of w (u_a - u_b)(log u_a - log u_b),
and R be the effective-resistance diameter. The Lean development gives 8 H <= R D, with strict inequality
when H > 0. Over experiments with H > 0, the infimum of D/H is 8/R, including when p is restricted to full
support (`sharp_rate`, `sharp_infimum`, `positive_infimum`). For each fixed full-support law, the modified
log-Sobolev constant is the infimum over densities and is at least 8/R.

What is known:

1. Single edge and its sharp uniform constant. S. G. Bobkov and P. Tetali, "Modified logarithmic Sobolev
   inequalities in discrete settings", J. Theoret. Probab. 19 (2006) 289-336,
   doi:10.1007/s10959-006-0016-3. Example 3.9 (pp. 304-305) gives, for the two-point chain,
   rho_0 >= (a + b)/2 + sqrt(ab), with equality when a = b (derivation left to the reader). For one edge
   of conductance w and law (p, q) this reads rate >= w (1/sqrt p + 1/sqrt q)^2 >= 8 w, with equality for
   the best rate at the balanced law: our theorem for a single edge. The linearization behind
   our sharpness step is Proposition 3.5: each constant is at most lambda_1, proved by applying the
   inequality to 1 + f/n and letting n grow. Proposition 3.6 puts the constants in a chain ending in
   lambda_1. (Proposition numbers as in the author-hosted preprint.)
2. Classical ingredients of the proof: the sharp two-point log-Sobolev inequality (P. Diaconis and
   L. Saloff-Coste, "Logarithmic Sobolev inequalities for finite Markov chains", Ann. Appl. Probab. 6
   (1996) 695-750; cited as reproduced in Bobkov-Tetali 2006, (3.11) p. 303, not re-read at source); the
   Dirichlet principle (f_i - f_j)^2 <= R(i, j) E(f, f) for effective resistance; the inequality
   E(u, log u) >= 4 E(sqrt u) (Bobkov-Tetali 2006, proof of Proposition 3.6, p. 301); and the
   linearization bound above. `Scalar.lean` makes the convexity reduction explicit.
3. Same quantity, uniform in the law, weaker constant. A. Schlichting and M. Slowik, "Poincare and
   logarithmic Sobolev constants for metastable Markov chains via capacitary inequalities", Ann. Appl.
   Probab. 29 (2019) 3438-3488, arXiv:1705.05135. Corollaries 2.9 and 2.11 (arXiv v2, pp. 22-24) give
   capacitary criteria for a mixed standard log-Sobolev inequality with an arbitrary entropy law and fixed
   conductance energy. Using the capacity bound 1/R in Corollary 2.11 and applying the square-root energy
   inequality gives a uniform modified log-Sobolev lower bound of 2/[R log(1 + 2e^2)], approximately
   0.725/R. The sharp bound 8/R is about 11 times as large as this derived bound. The derivation is ours;
   the paper does not state it.
4. The standard relations 4 alpha_LSI <= alpha_mod <= 2 lambda and the capacitary characterization are
   quoted in F. Muench, "A counterexample to a conjecture by Salez and Youssef", arXiv:2504.08055 (2025),
   pp. 3-5.
5. Sierpinski gasket. Conductance (5/3)^n is the standard renormalization r = 3/5 (M. Cucuringu and
   R. S. Strichartz, "Infinitesimal resistance metrics on Sierpinski gasket type fractals", Analysis 28
   (2008) 319-331, doi:10.1524/anly.2008.0917, p. 320). That the resistance diameter is 2/3 at every level,
   and hence the sharp infimum 12, we did not find stated; the Lean proves it.

The sources consulted in the prior-art search did not state the sharp uniform bound 8/R for general
networks or identify 8/R as the infimum over laws. The same argument gives the standard log-Sobolev
inequality Ent_p(f^2) <= (R/2) E(f), which is also sharp over laws.

On the three-vertex path with unit conductances, R = 2 and the uniform lower bound is 4. A numerical
minimization estimates the best rate at 6.0 for the uniform law and 4.08 for (0.49, 0.02, 0.49). Along
symmetric laws (a, 1-2a, a), the best rate tends to 4 as a tends to 1/2.

## Four-oscillator ring and dense-network Kuramoto synchronization

The four-oscillator measurement results in `Discovery.Ring` and `Discovery.Optimal` concern a fixed ring.
They do not bear on the open question of the critical connectivity for global synchronization of identical
Kuramoto oscillators on dense graphs. For that question, the dense-network prior-art report dated
2026-12-16 summarizes three 2026 preprints by K. P. O'Keeffe, not refereed. The reported interval for the
static threshold is 0.6929077 <= mu_c <= 0.717 (arXiv:2610.21271 and arXiv:2611.40684). The reported upper
bound for almost-everywhere convergence to synchrony is 0.717 (arXiv:2612.02130). The lower-bound paper
uses delta/(n-1) for minimum degree delta on n vertices. The upper-bound papers use augmented connectivity
(delta+1)/n, which is at least delta/(n-1).

Earlier upper bounds: R. Taylor, J. Phys. A 45 (2012) 055102, arXiv:1109.4451 (0.9395); S. Ling, R. Xu,
A. S. Bandeira, SIAM J. Optim. 29 (2019), arXiv:1809.11083 (0.7929); M. Kassabov, S. H. Strogatz,
A. Townsend, Chaos 31 (2021) 073135, arXiv:2105.11406 (0.75); S. Lepsveridze, S. Zhang, arXiv:2608.20010
(3/4 - eta). Lower-bound constructions: A. Townsend, M. Stillman, S. H. Strogatz, Chaos 30 (2020) 083142,
arXiv:1906.10627 (0.6828); R. Yoneda, T. Tatsukawa, J. Teramae, arXiv:2104.05954, doi:10.1063/5.0054271
(0.6838758, twisted states); E. A. Canale, arXiv:2209.06362 (11/16). These entries were read from arXiv
pages by the research agent and are not re-read here.

Other Discovery results: novelty against the literature is unassessed.
