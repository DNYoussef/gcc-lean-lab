> Historical snapshot from before 0.5.0. For current proof status see [the latest results](RESULTS.md). Its build commands, Lean version, audit figures and file references are from the Lean 4.19 release. Files it mentions under tools/, research/, external/ and exports/, the verification records and the full claim ledger (ledger/MERGED.md, ledger/MERGED-status.tsv) are not in this repository; ledger/status.tsv keeps the identifiers, section numbers, status and theorem names. The current Lean 4.28 build is described in [README.md](README.md).

# How many rounds identify a site or a vacancy?

**Synergetics in Lean 0.3.0 · Research note · 14 December 2026**

A site in an ideal face-centered cubic crystal can be identified up to symmetry by keeping its sequence of local walk counts. Lean proves the exact minimum number of rounds for every positive integer scale. The same number suffices if the site has been removed and the only data available are the **total** walk counts of the remaining graph.

| Question | Result | Status |
|---|---|---|
| How much history identifies an intact site? | Exactly $D=\lfloor 3m/2\rfloor$ rounds | Proved in Lean |
| When does ordinary color refinement reach the orbit partition? | Exactly $D$ rounds starting with a single color | Proved in Lean |
| How much global history identifies one vacancy? | Exactly $D$ rounds, with the same partition as the intact-site history at every earlier round | Proved in Lean |
| Can two inequivalent single vacancies leave isomorphic graphs? | No, at any positive scale | Proved in Lean |
| Can just one terminal value work? | Yes with a suitable self-loop weight. The case of zero weight is still open in general. | Weighted theorem proved in Lean |
| How much global history identifies two vacancies? | At least $4m$. Two specific pairs first split then. | Proved in Lean |
| Is $4m$ always sufficient for two vacancies? | No. Scales 7 and 8 require 29 and 33 rounds respectively. | Exhaustive exact computation outside Lean |

## 1. The graph and the theorem

At scale $m\ge1$ the sites are

$$
S_m=\{p\in\mathbb Z^3:\|p\|_\infty\le 2m,\ \|p\|_1\le 3m,\
p_1+p_2+p_3\equiv m\pmod2\}.
$$

Two sites are adjacent when their difference is a signed permutation of $(1,1,0)$. All twelve directions have weight one. A walk must stay in the crystal and may immediately reverse a step. The graph is uncolored. The symmetry key $K(p)$ is the descending triple of absolute coordinates.

Set $w_0(p)=1$ at every site. At each round update simultaneously by

$$
w_{t+1}(p)=\sum_{q\sim p} w_t(q).
$$

Thus $w_t(p)$ counts all walks of length exactly $t$ starting at $p$. Write $H_n(p)=(w_0(p),\ldots,w_n(p))$. Lean proves

$$
H_D(p)=H_D(q)
\quad\Longleftrightarrow\quad K(p)=K(q)
\quad\Longleftrightarrow\quad
\text{some automorphism of the graph sends }p\text{ to }q.
$$

For every $n<D$ two different keys have equal histories through $n$. The formal statements are `FCC.history_sharp`, `FCC.history_iff_key` and `FCC.history_iff_orbit` in the namespace `Synergetics`.

### One crystal in numbers

The scale-2 example has 201 sites, 948 contacts and 12 vertex classes. These are exact counts from the model.

| Site key | $w_1$ | $w_2$ | $w_3$ | Global total at round 3 after removing that site |
|---|---:|---:|---:|---:|
| $(0,0,0)$ | 12 | 144 | 1,728 | 186,192 |
| $(1,1,0)$ | 12 | 144 | 1,675 | 186,298 |
| $(3,3,0)$ | 7 | 60 | 561 | 190,924 |
| $(4,1,1)$ | 7 | 62 | 580 | 190,858 |

The first two sites look identical through round two. At round three the origin has 53 additional walks. Deleting it leaves 106 fewer walks in the graph. The factor of two is a theorem about the first difference at every scale.

## 2. Why the proof works

**No earlier round can succeed.** All $12^t$ words survive exactly when the starting point has enough room to every face,

$$
\|p\|_\infty+t\le 2m,\qquad \|p\|_1+2t\le3m.
$$

For even $m$, use $(0,0,0)$ and $(1,1,0)$. For odd $m$, use $(1,0,0)$ and $(1,1,1)$. Both witnesses of the appropriate parity attain the maximum at every round below $D$.

**To prove sufficiency, compare which faces can first be crossed.** Write $a\ge b\ge c\ge0$ for the sorted coordinates and $h=(3m-a-b-c)/2$. The first possible exits through the leading square and three diagonal faces occur at

$$
2m-a+1,\qquad h+1,\qquad h+c+1,\qquad h+b+1.
$$

The proof keeps the starting coordinate frame fixed throughout the walk. For each pair of inequivalent sites it finds a round when the permitted walk counts differ. Often every word surviving from one site survives from the other, and repeating one particular direction gives an additional word from the second site.

**The difficult case is an exact tie.** A square face at one site and a diagonal face at another can become accessible at the same round. When both sites already lie on a shared diagonal boundary, the resulting losses can be equal. The proof then counts one round further. It accounts separately for every face that becomes reachable in that extra round and proves those additions cannot cancel the difference. At scale 2 the keys $(4,1,1)$ and $(3,3,0)$ illustrate this case. Each has seven neighbors, and the next counts are 62 and 60.

Lean tracks one more fact in `FCC.History.witness`. When the chosen distinguishing time is $t>2$, the two sites, oriented so that each has decreasing absolute coordinates and nonnegative signs, allow the same displacements through radius $\lfloor t/2\rfloor$. Any walk that returns to its starting site in at most $t$ steps is confined to that radius. This is the reason the proof also applies to vacancies.

**A consequence for graph algorithms.** One-dimensional Weisfeiler–Leman color refinement keeps each old color together with the multiset of neighboring colors. The resulting color determines the walk history. Sites with all twelve directions available throughout the relevant rounds still receive the same color. Lean proves the exact threshold in `FCC.Refinement.sharp` using nested pairs and multisets, with no numerical hashing. Initial coordinates, element labels or precomputed degrees would change the information available at round zero.

## 3. One missing site

Let $T_t(p)$ count the length-$t$ walks starting anywhere after deleting $p$ and its incident edges. For every positive scale, every $n\ge0$ and every pair of sites, Lean proves

$$
\bigl(\forall t\le n,\ T_t(p)=T_t(q)\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall t\le n,\ w_t(p)=w_t(q)\bigr).
$$

At the first $t$ for which $w_t(p)\ne w_t(q)$,

$$
T_t(p)-T_t(q)=-2\bigl(w_t(p)-w_t(q)\bigr).
$$

To see where this comes from, split a walk hitting $p$ at its last visit to $p$. Write $W_p$ for the generating series of rooted walks, $R_p$ for walks returning to $p$, and $L_p$ for the total walks lost when deleting $p$. The coefficient identities proved in `Vacancy.Graph` amount to $L_pR_p=W_p^2$. The first different coefficient of the square changes by twice the first different rooted count, since the constant term is one. The geometric witness supplies equality of the required return counts. Two-step returns are handled separately by the degree.

A graph isomorphism preserves every global total. Conversely, the totals through $D$ identify the vacancy's original orbit, and an automorphism of the intact graph restricts to an isomorphism of the remaining graphs. Thus the sequence through $D$ is a complete isomorphism test for two single-deletion graphs from the same parent. This does not assert that each individual isomorphism extends to the parent.

For the 201-site graph Lean also proves `Vacancy.single_201`. The scalar $T_3$ alone identifies the original class. An independent direct calculation checked the first-difference identity on 1,886,132 unordered pairs of site classes across scales 1 through 14.

## 4. Progress on the original single-number conjecture

The original question asks if $w_D$ alone is always sufficient. Earlier rounds can distinguish two sites that might later tie. The history theorem supplies a way to constrain that possibility.

**The form of a counterexample.** The prior weak-majorization result already rules out any pair whose three partial sums $(a,a+b,a+b+c)$ are all ordered in the same direction. The theorem added in 0.3.0, `FCC.collision_requires_return`, proves that if distinct classes tie at $D$, they must have differed at some $s<D$ satisfying

$$
2s+A\le 3m+2,
$$

where $A$ is the larger maximum absolute coordinate. This puts a deadline on their initial separation. A proof that the two values cannot become equal again at $D$ would finish the original conjecture. An ordering reversal alone gives no equality, since integer differences can jump over zero.

An arbitrary-precision test compared every successive partition at every round through $D$ for all $1\le m\le60$. No two classes separated and then tied again. This is a stronger finite test than checking only $D$. For example, at scale 4 the count difference between $(5,3,0)$ and $(6,0,0)$ jumps from $+5$ to $-745$ in one round. This explains why trying to preserve the ordering would fail even if the conjecture holds. The earlier single-round modular scan through 200 is retained separately. The unweighted theorem is proved in Lean at scales 1 through 10 only.

**One scalar with a self-loop.** Keep a fixed nonnegative integer weight $b$ for the current site,

$$
g_0(p)=1,\qquad g_{t+1}(p)=b\,g_t(p)+\sum_{q\sim p}g_t(q).
$$

Then $g_D(p)=\sum_{i=0}^D\binom{D}{i} b^i w_{D-i}(p)$. Distinct histories give distinct polynomials. A pair first separated at time $s$ has a difference polynomial of degree exactly $D-s$. Each pair therefore rules out only finitely many weights. If the graph has $K$ site classes, Lean proves that some integer

$$
0\le b\le \binom{K}{2}(D-1)
$$

works for the whole crystal. A choice requiring no search is $b=13^D+1$. Its arithmetic can be expensive because the integers grow quickly. A single exact transcendental weight also works universally. Floating-point approximations do not inherit that guarantee. No choice of integer weight works earlier than $D$. In the exact tests at scales 1 through 60, the much smaller choice $b=1$ worked every time. The original question is precisely the case $b=0$.

## 5. Two missing sites

Lean proves a different lower bound of **$4m$ rounds**. Take

$$
p=(2m,m,0),\quad q=(-2m,m,0),\quad r=(-2m,-m,0).
$$

Compare deleting $\{p,q\}$ with deleting $\{p,r\}$. The individual vacancy contributions agree by reflection. Before round $4m$, no walk can visit both vacancies because the first coordinate changes by at most one at each step. At round $4m$ the overlap between the individual losses is exactly twice the number of walks joining the vacancies. Reflecting at the plane $y=0$ compares those numbers. A zigzag that stays strictly on the positive side gives a strict difference. Lean proves the surviving graphs are nonisomorphic and their histories first differ at $4m$.

**The universal upper bound $4m$ fails.** An exhaustive integer calculation over unordered pairs gave the following thresholds. Each pair class here uses all 48 signed coordinate permutations. At the first complete round, the single global total already separates all those classes.

| Scale | Sites | Candidate pairs | Pair classes | Distinct histories at $4m$ | First complete round |
|---:|---:|---:|---:|---:|---:|
| 1 | 38 | 703 | 28 | 28 | 4 |
| 2 | 201 | 20,100 | 534 | 534 | 8 |
| 3 | 586 | 171,405 | 3,972 | 3,972 | 12 |
| 4 | 1,289 | 830,116 | 18,440 | 18,440 | 16 |
| 5 | 2,406 | 2,893,215 | 62,694 | 62,694 | 20 |
| 6 | 4,033 | 8,130,528 | 174,244 | 174,244 | 24 |
| 7 | 6,266 | 19,628,245 | 417,216 | 417,215 | 29 |
| 8 | 9,201 | 42,324,600 | 895,752 | 895,751 | 33 |

At scale 7 keep the first vacancy at $(14,2,1)$. Put the second at either $(-12,-1,2)$ or $(-12,1,-2)$. The whole histories agree through 28. At round 29 the first graph has **71,850,564,528,600 fewer walks**. A separate arbitrary-precision calculation stepped through both actual graphs to verify this. The unequal total also certifies that the graphs are nonisomorphic. This counterexample concerns two vacancies only.

### A revised two-vacancy conjecture

All tested scales through 13 agree with the candidate threshold

$$
\boxed{D_2(m)=\max\!\left(4m,\left\lfloor\frac{9m-5}{2}\right\rfloor\right)}.
$$

Here $D_2$ is the least round at which the history of global totals distinguishes every unordered pair class. At the computed threshold a single total also works for all these scales. The following extension combines exact lower-bound witnesses with an exhaustive modular test at the indicated round.

| Scale | Unordered pairs | Distinct pair classes | First complete round |
|---:|---:|---:|---:|
| 9 | 83,637,711 | 1,763,680 | 38 |
| 10 | 154,185,580 | 3,244,450 | 42 |
| 11 | 268,598,253 | 5,641,188 | 47 |
| 12 | 446,422,140 | 9,364,784 | 51 |
| 13 | 713,116,495 | 14,942,522 | 56 |

The longer delay comes from two sites on opposite sides of the crystal whose transverse endpoint coordinates differ by opposite quarter turns. For short enough connecting walks, the octahedral faces cannot interfere. The remaining box constraints let us exchange two axes in the step schedule and reverse the one-dimensional counts. These operations keep every cross count equal. The two vacancy totals must therefore remain equal as well.

The original project archive contained this lower-bound argument as a research note for mathematical review (earlier release; not in this repository). Lean checks the $4m$ bound. The stronger estimate still awaits formal verification. The proposed universal upper bound remains open. In the computation, the scale 9–13 test uses arithmetic modulo $2^{64}$. Every class has a distinct residue, which implies distinct integer totals. A separate direct computation with arbitrary-precision integers confirms that the selected witness pairs first differ exactly at the candidate rounds for scales 7–13.

## 6. How to use the results

For an ideal unweighted cluster, compute the ordinary history to classify intact sites. If one site is missing, total each round over the surviving graph and compare the sequence to the vacancy classes. For a graph algorithm that must emit a single integer, use the weighted theorem or verify a smaller candidate weight on the specific graph. For two vacancies the scale-7 example is a useful regression test against assuming the diameter-based bound always suffices.

All of these conclusions assume the specified FCC contact graph with no geometric relaxation or rebonding after deletion. They identify structural equivalence. Predicting defect energies or catalytic activity requires additional physical information.

## Verification and files

The portable file `FCCWalkHistory.lean` contains the all-scale history proof, its orbit characterization, and the condition for a later scalar tie. It compiles with Lean 4.19.0 and its standard library. The archive `SynergeticsLean_0.3.0.zip` adds the vacancy, color refinement, and weighted theorems along with the computational tests. Its `VERIFICATION.md` records the build and audit. Lean checked all 45 main modules and 28 examples. The transitive audit of 1,505 theorem declarations found only `propext`, `Classical.choice` and `Quot.sound`. No numerical experiment is used as an assumption of the all-scale proof.
