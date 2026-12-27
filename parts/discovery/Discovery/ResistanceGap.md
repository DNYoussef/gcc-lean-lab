# Can resistance stand in for the spectral gap?

The spectral gap and the resistance are two numbers attached to a
reversible random walk on a finite network. On a connected network with at
least two vertices, a small resistance does force a large gap. For a
connected chain whose probabilities add up to one, though, resistance has
to grow with the number of states, and then it says less than one might hope.

## The two numbers

A network has edges e from a(e) to b(e) with conductance w(e) at least zero.
The energy of a function h on the vertices is the sum over edges of
w(e) (h(a(e)) - h(b(e)))^2.

- The resistance diameter R is the supremum of (h(i) - h(j))^2 divided
  by the energy of h, over all pairs i, j and all h with positive energy.
  See [diameter](Resistance.lean).
- A number g is a [Poincare constant](ResistanceGap.lean#L53) for a
  probability law p if g times the variance of h under p is at most the
  energy of h, for every h. For a reversible chain with stationary law p,
  with the energy equal to its Dirichlet form, the largest such g is the
  spectral gap.

## What Lean checks

Conductances are nonnegative and there are at least two vertices.

- [poincare_of_diameter](ResistanceGap.lean#L65): on a connected network 4/R is a Poincare
  constant for every probability law.
- [diameter_of_poincare](ResistanceGap.lean#L120): if every mass is at least m > 0 and
  g > 0 is a Poincare constant, then R is at most 2/(m g). Connectedness
  follows from the hypotheses.
- [card_le_diameter](ResistanceGap.lean#L218): on a connected network with n vertices and
  total conductance W, n - 1 is at most R W.
- [chain_diameter](ResistanceGap.lean#L230): take a probability law p, a stochastic matrix P
  and the weight p(x) P(x,y) / 2 on each ordered pair. If this network is
  connected then R is at least 2(n - 1).

So no fixed bound on R can hold for connected chains whose number of states
grows.

## Dividing by the number of states does not repair it

Fix c > 0. Take connected reversible chains on n >= 2 states in which every
mass is at least c/n, and write r = R/n. The first two results place the
spectral gap between 4/(n r) and 2/(c r). With c fixed, a gap bounded below
by a positive number therefore bounds r. The converse fails.

Take two blocks of m states each, so n = 2m. From any state, step to each
state of the same block with probability (m - 1)/m^2 and to each state of
the other block with probability 1/m^2. The matrix is
[symmetric](ResistanceGap.lean#L259), its [rows add up to one](ResistanceGap.lean#L262), and the law is uniform.

- [blocks_controls](ResistanceGap.lean#L306) gives R at most 3n.
- [blocks_poincare_le](ResistanceGap.lean#L339) gives every Poincare constant at most 4/n.

Hence r stays at most 3 while the gap tends to zero.
[resistance_not_enough](ResistanceGap.lean#L364) states this: for each g > 0 some m
gives a connected chain with R at most 3n for which g is not a Poincare
constant.

## Earlier work

These facts are classical. The value here is that they are checked for this
library's own definitions.

- D. Aldous and J. A. Fill,
  [Reversible Markov Chains and Random Walks on Graphs](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf),
  unfinished monograph, 2002, recompiled 2014. Proposition 3.18, p. 80,
  bounds the largest mean commute time of an n-state chain below by
  2(n - 1), with equality for random walk on the complete graph.
  Corollary 3.11, p. 71, turns commute time into effective resistance.
  Corollary 3.12, p. 71, is Foster's theorem: conductance times effective
  resistance, summed over edges, equals n - 1. Lemma 4.25, p. 132, is
  the bound by 2/(m g), written with the relaxation time, m being the
  smallest mass. Example 4.35, p. 141, joins two complete graphs on m
  vertices by a perfect matching and gives relaxation time m/2.
- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer,
  [Markov Chains and Mixing Times](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf),
  second edition, 2017. Proposition 10.7, p. 132, is the commute time identity.
  Exercise 10.20, p. 149, is Foster's identity for simple graphs.

## What is not proved

The library defines R as a supremum. It does not prove that this equals the
largest electrical resistance, and it has no commute times. The match
with the books uses that translation, which is on paper. Lean proves the
inequality n - 1 <= R W, not Foster's equality, and it does not prove that
2(n - 1) is attained. The largest Poincare constant is not constructed
as an eigenvalue.

## Replay

From the repository root with the pinned Lean 4.28.0 environment, run

    lake build Discovery
    lake env lean parts/discovery/Audit.lean
