# Discovery: references and prior art

What the literature already contains, checked against the sources on 2026-12-16. Each entry says where in
the source the statement sits and how it relates to the Lean statement here. "Not found" means not found in
the sources searched; it is not a proof that the result is absent.

## Entropy dissipation and resistance (`Discovery.Entropy`, `Discovery.Gasket`)

The Lean statement: on a finite connected network with conductances w, for every positive equilibrium law,
8 H <= R D, where H is the relative entropy, D = sum over edges of w (u_a - u_b)(log u_a - log u_b) is the
entropy production (in standard terms E(u, log u)), and R is the resistance diameter; the infimum over laws
and normalized positive densities of D / H is exactly 8 / R and is not attained (`sharp_rate`,
`sharp_infimum`). In standard terms: the modified log-Sobolev constant is at least 8 / R for every law, and
its infimum over laws is 8 / R.

What is known:

1. One edge, exactly. S. G. Bobkov and P. Tetali, "Modified logarithmic Sobolev inequalities in discrete
   settings", J. Theoret. Probab. 19 (2006) 289-336, doi:10.1007/s10959-006-0016-3. Example 3.9
   (pp. 304-305) gives, for the two-point chain, rho_0 >= (a + b)/2 + sqrt(ab), with equality when a = b
   (derivation left to the reader). For one edge of conductance w and law (p, q) this reads
   rate >= w (1/sqrt p + 1/sqrt q)^2 >= 8 w, with the minimum at p = 1/2: our theorem for a single edge.
   Proposition 3.6 (p. 300), rho_0 <= lambda_1, is the linearization behind our sharpness step.
2. Every proof step is classical: the sharp two-point log-Sobolev inequality (P. Diaconis and
   L. Saloff-Coste, "Logarithmic Sobolev inequalities for finite Markov chains", Ann. Appl. Probab. 6
   (1996) 695-750; cited as reproduced in Bobkov-Tetali 2006, (3.11) p. 303, not re-read at source); the
   Dirichlet principle (f_i - f_j)^2 <= R(i, j) E(f, f) for effective resistance; the inequality
   E(u, log u) >= 4 E(sqrt u) (Bobkov-Tetali 2006, proof of Proposition 3.6, p. 301); and the
   linearization bound above.
3. Same quantity, uniform in the law, weaker constant. A. Schlichting and M. Slowik, "Poincare and
   logarithmic Sobolev constants for metastable Markov chains via capacitary inequalities", Ann. Appl.
   Probab. 29 (2019) 3438-3488, arXiv:1705.05135. Corollaries 2.9 and 2.11 (arXiv v2, pp. 22-24) give
   log-Sobolev inequalities for any probability law against the fixed conductance energy, in terms of
   capacities. With capacity >= 1 / R they imply a modified log-Sobolev constant of about 0.725 / R for
   every law, about 11 times weaker than 8 / R. That corollary is our derivation; the paper does not state
   it.
4. The standard relations 4 alpha_LSI <= alpha_mod <= 2 lambda and the capacitary characterization are
   quoted in F. Muench, "A counterexample to a conjecture by Salez and Youssef", arXiv:2504.08055 (2025),
   pp. 3-5.
5. Sierpinski gasket. Conductance (5/3)^n is the standard renormalization r = 3/5 (M. Cucuringu and
   R. S. Strichartz, "Infinitesimal resistance metrics on Sierpinski gasket type fractals", Analysis 28
   (2008) 319-331, p. 320). That the resistance diameter is 2/3 at every level, and hence the sharp
   infimum 12, we did not find stated; the Lean proves it.

Not found in the sources searched: the sharp constant 8 / R on general networks, and the identification of
its infimum over laws with 8 / R. This is the part of `Discovery.Entropy` that appears to be new. The same
proof also gives the standard log-Sobolev inequality Ent_p(f^2) <= (R / 2) E(f), also sharp over laws.

For a fixed law the best rate can exceed 8 / R. On the 3-vertex path with unit conductances (R = 2,
8 / R = 4) a numerical computation gives 6.0 at the uniform law and 4.08 at (0.49, 0.02, 0.49); it
approaches 8 / R only as the law splits evenly between the two ends. That the best rate stays strictly
above 8 / R for every fixed full-support law is checked numerically here, not proved.

## Four-oscillator ring and dense-network Kuramoto synchronization

`Discovery.Ring` and `Discovery.Optimal` are about choosing measurements on a four-oscillator ring. They do
not bear on the open question of the critical connectivity for global synchronization of identical Kuramoto
oscillators on dense graphs. For that question the current state, all 2026 preprints, not refereed:
0.6929077 <= mu_c <= 0.717 (K. P. O'Keeffe, arXiv:2610.21271 for the lower end and arXiv:2611.40684 for the
upper end; arXiv:2612.02130 for the dynamical version). Earlier upper bounds: R. Taylor, J. Phys. A 45
(2012) 055102, arXiv:1109.4451 (0.9395); S. Ling, R. Xu, A. S. Bandeira, SIAM J. Optim. 29 (2019),
arXiv:1809.11083 (0.7929); M. Kassabov, S. H. Strogatz, A. Townsend, Chaos 31 (2021) 073135,
arXiv:2105.11406 (0.75); S. Lepsveridze, S. Zhang, arXiv:2608.20010 (3/4 - eta). Lower-bound
constructions: A. Townsend, M. Stillman, S. H. Strogatz, Chaos 30 (2020) 083142, arXiv:1906.10627
(0.6828); R. Yoneda, T. Tatsukawa, J. Teramae, arXiv:2104.05954, doi:10.1063/5.0054271 (0.6838758,
twisted states); E. A. Canale, arXiv:2209.06362 (11/16).

Other Discovery results: novelty against the literature is unassessed.
