# How many walks reveal a crystal’s symmetries?

**Synergetics 0.5.0 · Lean 4.28.0 · Mathlib v4.28.0**

This repository presents the 0.5.0 material on Lean 4.28.0. The original 0.5.0 release ran on Lean 4.19 and included additional modules and adapters.

The most useful dividing line is whether the two vacancy arrangements can be compared by reflections. For the comparable arrangements the sharp worst-case depth is $4m$. Beyond that class, two different holes can hide their relative orientation for longer, even if every local walk count and the full triangle of squared distances to the origin agree.

## Results at a glance

| Question | Answer | Evidence |
|---|---|---|
| Does the whole site history through $D=\lfloor3m/2\rfloor$ classify every site? | Yes, and $D$ is minimal. | Earlier Lean theorem at all positive scales |
| Does just the **last** ordinary count at $D$ classify every site? | Proved on two central regions and for comparable keys. The unrestricted statement remains open in this project. | Section 3 gives the restricted all-scale results with their hypotheses. The unrestricted check covers scales 1-5 here (`FCC.finite_range`). Scales 6-11 were checked in Lean in the original 0.5.0 release (Lean 4.19) by modules that are not in this repository; the modular search through 250 is separate computational evidence |
| Do global totals after two deletions through $4m$ classify the missing pair? | **No for every $m\ge7$.** Even the surviving graphs can be nonisomorphic. | Lean counterexample family |
| Is $D_2=\max(4m,\lfloor(9m-5)/2\rfloor)$ the least depth that distinguishes all inequivalent missing pairs at each positive scale? | At every positive scale some comparison requires at least this depth. Sufficiency for all comparisons remains open. | Lean lower bound (`pair_lower_bound_revised`). A single global total at $D_2$ distinguished every pair class at scales 1-17 in the computations |
| Do distance and angle resolve the ambiguity? | With matched endpoint classes and an axial anchor, squared distance suffices. In general even the Gram matrix fails. | Lean positive theorem and counterexample |
| Can we recognize joint symmetry if both coordinates are known? | Yes. One common signed permutation gives an exact test. There is also an equivalent construction with two ordinary counts in a larger intact graph. | Lean at all scales |

### The model

Take the integer triples $p=(x,y,z)$ with

$$
\max(|x|,|y|,|z|)\le 2m,\qquad |x|+|y|+|z|\le 3m,\qquad
x+y+z\equiv m\pmod 2 .
$$

An edge changes exactly two coordinates by one in either direction. This is the ideal truncated-octahedral face-centered cubic contact graph. The graph is unweighted, and a walk may revisit sites. Deletion removes a site and its incident edges without moving the surviving sites. The results concern this graph, with no assumptions about material relaxation or chemical energies.

If $A$ is its adjacency matrix, $w_t(p)=(A^t\mathbf1)_p$ counts walks of length $t$ starting at $p$. If $B$ is the surviving adjacency matrix after deleting $\{p,q\}$, then $T_t(p,q)=\mathbf1^\top B^t\mathbf1$ counts all length-$t$ walks in that graph. These two observations have different inputs and different conjectures.

## 1. Why the old pair depth fails

At scale 7, use

$$
p=(14,2,1),\qquad q=(-12,-1,2),\qquad r=(-12,1,-2).
$$

Remove $\{p,q\}$ in one graph and $\{p,r\}$ in the other. The original graph has 6,266 sites. Both graphs have 6,264 survivors. The second holes have the same sorted absolute coordinates. The starting site $p$ is identical. In the two transverse coordinates the options are opposite quarter-turns of $(2,1)$.

| Quantity | Both choices |
|---|---:|
| Squared length of $p$ | 201 |
| Squared length of second site | 149 |
| Dot product with $p$ | −168 |
| Squared separation | 686 |
| Sequence of surviving totals at lengths 0–28 | Identical |

The Lean kernel checks the exact integer identity

$$
T_{29}(p,r)-T_{29}(p,q)=71{,}850{,}564{,}528{,}600.
$$

Isomorphic graphs have identical totals at every length. This gap proves nonisomorphism even if the entire embedding and all vertex labels are forgotten. The exact identity is `Vacancy.Twist.seven`. Both totals were also computed by an independent arithmetic test in the earlier release; that output file is not in this repository.

### The all-scale argument

For every $m\ge7$, put $a=2$ at odd scales and $a=3$ at even scales. Set

$$
p=(2m,a,1),\qquad q=(-2m+2,-1,a),\qquad r=(-2m+2,1,-a).
$$

1. The local histories of $q$ and $r$ agree forever. A first-visit decomposition relates the global totals after deletion to the counts of walks between the missing sites in the original graph. With the endpoint classes fixed, equality of the two total histories through any length is **equivalent** to equality of those cross-walk histories. At the first split, the difference of global totals is twice the difference of cross counts.
2. Retain just the six square walls. For any walk length, exchange the transverse coordinate schedules and reverse the corresponding one-dimensional walks. This preserves the number of walks from $p$ to either target in the resulting box.
3. The crystal also has eight diagonal walls. Until $L=\lfloor(9m-5)/2\rfloor$, none can affect a connecting walk differentially. At $L$, the walks that reach the forbidden side have an especially restricted set of steps. In rotated coordinates $y+z$ and $y-z$, their counts reduce to binomial coefficients.
4. A strict binomial inequality survives the possible square-wall correction at even scales. More walks to $q$ are lost. The original counts therefore split exactly at $L$, and the deletion totals split there too.

For odd $m$, with $s=(m-1)/2$, the difference $T_L(p,r)-T_L(p,q)$ is exactly

$$
2\left[
\binom{L}{2m-2-s}\binom{4m-2}{2m-3}
-
\binom{L}{2m-3-s}\binom{4m-2}{2m-2}
\right].
$$

The earlier east–west example still gives a lower bound of $4m$ at all positive scales. Combining both witnesses proves that $D_2$ is **necessary**. A proof of sufficiency must deal with every pair, including pairs unrelated to either witness.

## 2. What the four theories contribute

**Walk histories recover the site type.** Sort the three absolute coordinates in descending order to form the key. Histories through $D$ identify the key at every scale. An automorphism therefore preserves radial quadrance, including at odd scales where the origin is absent.

**Coxeter symmetry recovers the common frame.** The group of the intact graph is the 48 signed permutations of the three coordinates, the reflection group $B_3$. A single group element acts on all sites simultaneously. The proof aligns six axial sites, then determines further sites from shorter neighbors and quadrance constraints. This removes the ambiguity between having two independent endpoint symmetries and having one symmetry of the whole pair.

**Rigidity separates continuous motion from discrete symmetry.** The placement with contact bars has precisely the six infinitesimal Euclidean motions, three translations and three rotational rates. An infinitesimal flex $u$ of the intact crystal therefore preserves every squared distance to first order, including between sites that share no bar. For a straight extrapolation of the velocity field, Lean proves

$$
Q(p+t u_p,q+t u_q)-t^2Q(u_p,u_q)=Q(p,q).
$$

This identity corrects the quadratic term of a straight extrapolation. It makes no claim that a straight extrapolation is an exact finite rotation.

**Rational trigonometry tests what lengths can detect.** Quadrance is squared distance. Spread is squared sine for the nonzero vectors here. The counterexample has equal endpoint norms and dot products, so these scalars cannot distinguish it. The obstruction persists under the first-order calibration just described. The theorem `Vacancy.twist_obstruction` combines these facts with the delayed walk split.

### A class solved for the finite FCC model in `Vacancy.Wave.detects_chains_iff`

Suppose both candidate arrangements have the same two individual endpoint classes. A coordinate sign reflection or a coordinate interchange can move one endpoint from the same strict side of the mirror as the other endpoint to the opposite side. Each such step strictly increases quadrance. Lean proves a strict change in the opposite direction for the cross entry of $(2I+A)^{4m}$. This quantity is determined by the original, ordinary history. The stationary terms in the proof allow a strict inequality to propagate within an open half-crystal.

These comparisons compose. All the pairs linked by such chains are separated by the original deletion histories through $4m$, and some require that many rounds. Equal-quadrance twists lie outside this comparison order.

If one endpoint is on a coordinate axis, all relative placements with fixed endpoint classes are comparable or equivalent. For this case each of the following tests gives the same classification.

- A common signed permutation, allowing the two missing sites to exchange places.
- Isomorphism of the two surviving graphs.
- Equality of the global totals through $4m$.
- Equality of quadrance, including the calibrated version under independent infinitesimal flexes of the intact frameworks.

There is also a case with only **one known endpoint class**. Place the known axial anchor to the right of the second site, with an $x$-gap greater than $D$ in each arrangement. No cross walk is possible before the single-site history has resolved the second endpoint. The total history recovers the unknown class and then the relative placement. See `Vacancy.distant_axis`.

## 3. Progress on the ordinary terminal count

For every scale, the terminal count alone works for all sites within the cube $\max |p_i|\le\lceil m/2\rceil$. When $D\ge300$, the cube extends to $\max |p_i|\le\lfloor2D/5\rfloor$. The proofs use comparisons of walk losses through the crystal faces. The second result explicitly pays for walks that cross the square walls.

For a key $(a,b,c)$ with $a\ge b\ge c\ge0$, compare the diagonal heights

$$
(a+b+c,\ a+b-c,\ a-b+c)
$$

lexicographically. In the proved ordering result only the site with the **smaller** height triple has to be inside the relevant cube. The earlier comparison theorem also separates keys whose partial sums $(a,a+b,a+b+c)$ are ordered componentwise. Any remaining counterexample must evade both tests, must differ in an earlier round, and must return to equality exactly at $D$. The scale-4 example `FCC.reversal` cautions against assuming that the numerical order never switches.

**A shorter exact test works everywhere.** Retain the count at $D$ and the initial segment of counts through

$$
C(m)=
\begin{cases}
\min(D-1,\lfloor(m+D+1)/2\rfloor), & D<300,\\
\lfloor(4D+7)/5\rfloor, &D\ge300 .
\end{cases}
$$

For example, at scale 200 keep lengths 0–241 and 300. Discard 242–299. This is a theorem about which observations to store. A recurrence can still need the intermediate rounds to calculate the last one. No minimality claim is made for this selection.

### An alternative when coordinates are available

Encode the ordered pair by $p+(4m+1)q$ in a larger intact crystal at scale $M=4m(4m+2)$. The low coordinate lies between $-2m$ and $2m$, so balanced integer division recovers both digits uniquely. A signed permutation acts on them together. The encoded site lies in the central cube, where one terminal walk count is proved sufficient. Taking the maximum of the counts for the two possible endpoint orders gives an exact unordered invariant. `Vacancy.Probe.unordered_iff_orbit` proves the equivalence. This construction needs the coordinates, two count evaluations and a larger graph. In practice directly testing 48 symmetries is cheaper.

## 4. What would finish both conjectures?

`Vacancy.joint_reduction` proves an equivalence. At each positive scale, the conjunction of the two requested claims is true exactly when the following three statements hold.

1. **Separate the remaining site keys.** Prove that two incomparable keys satisfying `FCC.FarCrossing` cannot have equal terminal counts.
2. **Recover the two individual endpoint classes.** Prove `Vacancy.Wave.RecoversEndpoints` at $D_2$. Compare two pairs of distinct sites at positive scale. Suppose the deletion totals agree at every round through $D$, one endpoint class matches and the other differs. Then `Vacancy.pair_cancellation` puts the first difference of the unmatched site counts and the first difference of the cross-walk counts at the same round by $D$, with the same signed size.
3. **Resolve incomparable orientations.** For matched endpoint classes with neither first-pair site axial, show that equal intact cross counts through $D_2$ imply a common symmetry whenever neither reflection chain exists. This is `Vacancy.NonaxialCross`.

The most targeted next test is the third statement. Fix the two keys, enumerate their relative orientations modulo common signed permutations and endpoint exchange, and remove every pair ordered by a reflection chain. The surviving comparisons include the extremal quarter turns. A general proof needs a bound on the first uncancelled boundary contribution, including ties involving several faces. This is a research direction.

## 5. Finite checks

| Scale | Sites | Unordered pairs | Pair classes | First candidate complete length | Distinct totals at that length |
|---:|---:|---:|---:|---:|---:|
| 7 | 6,266 | 19,628,245 | 417,216 | 29 | 417,216 |
| 14 | 46,929 | 1,101,142,056 | 23,056,320 | 60 | 23,056,320 |
| 15 | 57,466 | 1,651,141,845 | 34,547,744 | 65 | 34,547,744 |
| 16 | 69,473 | 2,413,214,128 | 50,468,784 | 69 | 50,468,784 |
| 17 | 83,046 | 3,448,277,535 | 72,080,676 | 74 | 72,080,676 |

At scales 14–17 the program counts orbits independently by Burnside's lemma, checks the total multiplicities and tests one representative per orbit. It computes the lost walks modulo $2^{64}$ using the two-hole recurrence. The intact total is common to every pair. Distinct residues certify distinct integers if the implementation is correct. A modular tie would need an exact check. The site search uses the same principle modulo $2^{61}-1$. These computations are separate from the Lean kernel audit. They give evidence at specified scales without settling a universal quantifier.

## 6. Other geometric objectives

| Objective | Proved in this repository | Remaining boundary |
|---|---|---|
| FCC and E₈ packing | Lebesgue fractions covered inside growing balls converge to $\pi/\sqrt{18}$ and $\pi^4/384$ for the exhibited packings, even with moving observation centers. Both are lower bounds for unrestricted optima. A Fourier cosine criterion gives an upper bound for arbitrary separated sets under explicit analytic conditions. | The local E₈ sharp upper bound needs the spectral witness. The local Kepler upper bound also remains outstanding. The two external projects are separately versioned. |
| Foam | At volume $32r^3$, the minimum area among affine images of the flat Kelvin cell is $r^2(12+24\sqrt3)$. Equality holds exactly for similarities. Six reference tetrahedron edges test equality. The proof covers Lebesgue volume, 14 boundary charts, null face overlaps and tiling transport. | This leaves general equal-volume foams and curved interfaces unresolved. |
| Hat | In a tiling of the plane by exact eight-kite Hats on the common kite grid, each tile has an opposite-handed neighbor among five specified probes. Any finite selection of $n$ tiles of one hand has at least $n/8$ distinct opposite-handed probe neighbors in that tiling. Both hands occur infinitely often in it. | The proof assumes grid alignment. It does not force a hierarchy or prove full geometric aperiodicity. |
| Origami | A single jointly continuous sheet map folds the original four-panel A-module net onto the entire boundary of $A_2$. Each panel retains its metric and every panel’s relative interior avoids each other closed panel throughout. | Ideal zero thickness. Boundary contact is allowed. General nets and finite thickness require separate analysis. |
| Gyrovector spaces | Möbius and Einstein laws, isometric gyrations, scalar multiplication, hyperbolic distance, constant-speed geodesics, the hyperboloid model and Lorentz boost composition for any real inner-product space, including infinite dimensions. | Speed limit one. The hyperbolic metric is an explicit function. Completeness, geodesic uniqueness and variable curvature are outside the claims. |

The separate density proofs are tied to the same definition of upper density. In the original 0.5.0 release (Lean 4.19), the interface was checked against the definitions extracted from both pinned external packing projects, with the corresponding external optimality theorem as an explicit premise. Those adapter files, source inventories and hash reports are not in this repository, and neither external proof tree was kernel-replayed. The global optimality of the FCC and E8 densities is therefore not proved here.

## Reading and verification

This part contains `Examples.lean`, `Audit.lean`, `ledger/Theorems.tsv` and the proof files under `Synergetics/`. Start with `GraphQuestions.lean` for the logic of the open questions, `JointRecovery.lean` for the synthesis and `TwistExact.lean` for the counterexample. Older guide files document historical stages. The claims and status above supersede those earlier progress reports.

Further reading includes [walk counts at a single vertex](https://arxiv.org/abs/2409.03690), [rooted cospectrality and reconstruction](https://arxiv.org/abs/2408.02488), [the Hat paper](https://arxiv.org/abs/2303.10798), [Flyspeck](https://arxiv.org/abs/1501.02155), [the independent Lean Kepler project](https://github.com/lispc/kepler-conjecture-lean4/tree/c749be94c94b513cc40d6094ceb95bf72b02053b), [the higher-dimensional packing project](https://github.com/math-inc/Sphere-Packing-Lean/tree/1e98fb493088948ca7bbf47d7faed49cc5b39fc4) and [the report on the dimension-eight proof](https://arxiv.org/abs/2604.23468). These references provide context. No priority or novelty claim is made.
