# Uniform tree masses by a coupling

The [finite entropy estimates](../coupling/README.md) formalize part of
the following argument for the hypotheses in UniformNetwork.lean.
Source model from Lean-Publication-Assessment.pdf, page 7. Use the ordinary
and modified multipliers and the convention on edges from Resistance.md.
Count each edge once in the conductance-weighted difference form E.
Write E(f) for E(f,f). Here L is the least nonnegative constant for which
entropy of f^2 is at most 4 L E(f) for every nonnegative field f. Take M
to be the least nonnegative constant for which entropy of u is at most
M E(u,log u) for every strictly positive field u. Both multipliers are
optimal throughout. This argument extends beyond the Lean-checked result.

## Replace tree and spine values in one step

Take two rooted binary trees on n^2 and `1023*n^2` vertices. Their maximum
depth h is O(log n), as for complete binary trees filled by levels. Join
the roots with n edges, inserting n-1 interior vertices. Give every edge
conductance n and every vertex the same probability. All edges count once.
Let p = 1/1024 and `e = (n-1)/(1024*n^2+n-1)`. For any positive field f of
unit energy, write x and y for its values on the first and second roots.
Cauchy-Schwarz on a path of k edges bounds the squared difference between
its ends by k/n. Thus the squared oscillation of f is at most 1 + 2h/n.

Select a uniform vertex and let F be its value. On tree vertices set G to
the corresponding root value. At every interior point of the spine set G
to x with probability p and y otherwise. This auxiliary randomness only
splits finite probability atoms. The first root receives total probability
`(1-e)*p + e*p = p` and the other receives 1-p, even if their values agree.
The conditional squared error on a tree is at most h/n and on the spine is
at most 1 by the same path bound. Thus E[(F-G)^2] <= h/n + e.

## A shift-independent entropy bound

Set `U = G + t*(F-G)` for 0 <= t <= 1. Its values stay between the positive
extremes a,b of f. Put m = E[U^2]. The entropy E[U^2 log(U^2)] - m log m
has derivative `2 E[S*(F-G)]` with S = U log(U^2/m). The elementary inequality
|z| <= |sinh z| at z = log(U/sqrt(m)) gives `m*S^2 <= (U^2-m)^2`. Averaging
and using `(b^2-U^2)*(U^2-a^2) >= 0` gives
`E[S^2] <= (b^2-m)*(m-a^2)/m <= (b-a)^2`.
The last inequality is equivalent to `(m-a*b)^2 >= 0`. This is the score
argument from Resistance.md applied on the coupling space, without any
extremizer assumption. Cauchy-Schwarz and the mean value theorem now bound
the absolute entropy difference by

    2 * sqrt(1 + 2h/n) * sqrt(h/n + e).

It tends to zero uniformly over all positive unit-energy fields, including
arbitrarily large constant offsets. This estimate need not decay as n^-2.
The proof only needs fixed slack.

## Input to the checked theorem

Let L0 be the ordinary two-point multiplier at p with unit conductance.
Testing (1,0) gives `4L0 >= p*log(1024) > 6p`. In particular the displayed
error is at most L0/6 for all sufficiently large n. The entropy of G^2 is
at most `4L0*(x-y)^2` by definition. When |x-y| <= x/10, both values lie
between `0.9*max(x,y)` and max(x,y). The entropy of G^2 is bounded above by
its variance divided by its mean, using log t <= t-1. Thus it is at most
`4p*(x-y)^2/0.81 <= 5p*(x-y)^2 <= (10/3)*L0*(x-y)^2`.
These give the two entropy estimates in UniformNetwork.Estimates.

For the ordinary multiplier L on the whole graph, use fields constant on
each tree and linear on the spine. Their energy is (x-y)^2. Condition on
being in the trees or the spine interior. By convexity of t log t the
entropy dominates the weighted conditional entropies. Keeping only the
tree event gives `L >= (1-e)*L0`, hence `L >= (23/24)*L0` for sufficiently
large n. If the interior is empty, the tree event has probability one.

The off-spine edges satisfy Q >= 4R by the scalar inequality applied to
each positive pair, where R sums their energy and Q their modified
dissipation. A modified test u > 0 can be written u=f^2. If E(f)>0, scale f
to unit energy. Entropy and dissipation both scale quadratically in f.
For zero energy the graph is connected and the test is constant. Thus
any nonnegative bound for all normalized tests is admissible globally.
Use all such positive normalized fields as the index set A in
UniformNetwork.multiplier_gap. Extend the restriction of each field to the
spine by its last value beyond index n. Set H to its full graph entropy of
the square, R to its off-spine energy and Q to the off-spine contribution
to E(f^2,log(f^2)). Since M is least among global admissible constants, it
is at most every normalized admissible bound. This supplies the hypothesis
called best in Lean.

Under these identifications the Lean result gives a lower bound of
`L0/(25000*n^2)` for the ordinary-minus-modified gap. Here is the
matching upper estimate from the Resistance.md argument. It uses the
same multiplier convention. The upper estimate is a written argument.

## Upper estimate for this finite graph

Write T = 1 + 2h/n, D(u) = E(u,log u) and P for expectation under the
vertex law. The path estimate gives squared oscillation at most T times
energy. We have L > 0 by testing a nonconstant positive field. The square
root inequality gives M <= L.

Take a maximizing sequence for L with E(f) = 1. If the minima are
unbounded, pass to a subsequence f = c + g with c tending to infinity
and 0 <= g <= sqrt(T). The ordinary quotient stays unchanged by scaling.
The edge estimate below gives D(f^2) tending to 4, so testing M at f^2
gives M = L. Otherwise compactness gives a maximizer. It is positive.
At a zero next to a positive vertex an infinitesimal increase has
entropy derivative zero and negative energy derivative. This would
increase the quotient. Connectivity rules out any other zero.

Set m = P(f^2) and S = f log(f^2/m). Write K for the conductance
Laplacian and p_i for the vertex probabilities. Differentiating
Ent(f^2) - 4 L E(f) at the maximizer gives (Kf)_i = p_i S_i/(4 L).
In particular P(S) = 0. The score estimate above gives P(S^2) <= T.
For each edge with distinct endpoint values x,y, cut at a threshold
between them. All currents through the cut have the same sign, so each
absolute edge current is at most the total positive injection,
P(abs S)/(8 L) <= sqrt(T)/(8 L). Since every conductance is n,
each squared drop is at most T/(64 L^2 n^2).

Let B be the oscillation of log f. Pair the Laplacian equation with
-1/f. The sum A of n (x-y)^2/(xy) over edges is
(log m - P(log(f^2)))/(4 L) <= B/(2 L). Also E(log f) <= A since
the absolute log difference is at most abs(x-y)/sqrt(xy). Hence
B^2 <= T A <= T B/(2 L), giving A <= T/(4 L^2).

For t = (x-y)/(x+y), the edge contribution to D(f^2) - 4 E(f),
divided by its conductance, is 4 (x-y)^2 (atanh(t)/t - 1), zero at
equality. The positive powers in the series for atanh(t)/t have
coefficients at most 1/3. Thus the excess is at most (x-y)^4/(3xy)
before multiplication by n. Sum using the maximum squared drop and A
to get D(f^2) - 4 <= T^2/(768 L^4 n^2). The same edge estimate tends
to zero for fixed graph and unbounded minima because drops stay bounded.
Testing M with Ent(f^2) = 4 L now gives

    L - M <= L (D(f^2) - 4)/4 <= T^2/(3072 L^3 n^2).

Together with the positive lower bound on L, this gives the proposed
order in writing. The formal results cover transport, finite mass
splitting and the conditional comparison. The tree construction,
path estimates and multiplier identification still need Lean proofs.
