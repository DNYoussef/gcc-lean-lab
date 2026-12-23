> Historical snapshot from before 0.5.0. For current proof status see [the latest results](RESULTS.md). Its build commands, Lean version, audit figures and file references are from the Lean 4.19 release. Files it mentions under tools/, research/, external/ and exports/, the verification records and the full claim ledger (ledger/MERGED.md, ledger/MERGED-status.tsv) are not in this repository; ledger/status.tsv keeps the identifiers, section numbers, status and theorem names. The current Lean 4.28 build is described in [README.md](README.md).

# Can one walk count identify a site in a crystal?

> Historical review for release 0.2.0. See [the 0.3.0 follow-up](HISTORY.md) for the all-scale history proof, vacancy theorems and scalar progress at that stage.
>
> Correction to Section 4. A terminal collision in the proposed subcase would refute the conjecture. A separation proof for that subcase would settle only those comparisons. By `conjecture_iff_crossing`, the full result needs separation of every incomparable key pair at every positive scale.

**Synergetics in Lean · Research review · 14 December 2026**

The 201-site crystal has a precise answer. Given its contact graph alone, assign every site the number 1. Three times, simultaneously replace each value with the sum of its neighbors' values. Two sites finish with the same number exactly when a symmetry of the graph takes one to the other. Two rounds leave different classes tied. Lean checks both claims.

For the whole family, the proposed first separating round $D=\lfloor 3m/2\rfloor$ is **proved to be necessary**. It is sufficient through $m=10$ in Lean. An independent exhaustive computation found no counterexample through $m=200$. The general sufficiency claim remains unresolved here.

## 1. What the two new sources change

The foundations guide establishes a chain from pair counting through affine geometry, measured volume, certified subdivisions and exact lattice distances. The status ledger links 59 of 1,331 records to particular statements in that release. Only 11 rows carry the status **Proved**. The other links include hypotheses, limited statements and counterexamples. This makes it possible to identify precisely where another proof is needed.

The main distinction concerns the crystal itself. The certified ordinary FCC distance ball of radius three has 147 sites. The 201-site solid has a different boundary. For instance, $(4,0,0)$ belongs to the latter and is outside the former. The new code proves an explicit connection at the level of a **single step**, then defines the finite solid separately. The existing ledger entry `syn1_10-C17` was extended with that limited result. The walk conjecture is a research extension of the notebook.

| Area | Existing mathematical tool | Specific next use |
|---|---|---|
| Discrete geometry | Exact FCC neighbors, graph distance, integer volume | Use the 948-contact cluster as a lower-bound construction. A proof of optimality would still need an upper bound for all competing packings. |
| Computer science | A verified recurrence on one representative per orbit, with multiplicities | Supply test graphs on which a graph algorithm has a known minimum number of rounds. Test both under-separation and false splitting of equivalent sites. |
| Chemistry and materials | Twelve site classes and a checkable contact graph | Reduce equivalent single-site calculations in an ideal clean cluster. Compare with the vacancy experiment in Section 5. Recompute allowed symmetries for an alloy, substrate or field. |
| Statistical physics | $w_t/12^t$ is a survival probability for a walk killed on exit | Compare how a boundary suppresses diffusion from different sites. Element-dependent jump rates require a new weighted model. |
| Mechanics and numerical geometry | The tetrahedral determinant measures real volume. The dissection proofs check coverage and disjoint interiors. | Build a checker for proposed tetrahedral meshes. Use signed orientation to flag inversions. Separately check whether a bar framework's first-order motion is blocked at second order. |
| Topology | Explicit vertex, edge and face incidences, with Euler hypotheses visible | Formalize the normalized jitterbug path with all 66 nonoverlap inequalities. Separately test parity obstructions to a specified move on triangulated carbon cages. Neither project follows from the shell formula alone. |

Two useful external targets are the [configuration space of twelve spheres touching a central sphere](https://arxiv.org/abs/1611.10297) and [the fullerene problems discussed by Bille and coauthors](https://doi.org/10.1021/acs.jcim.4c01997). A path between two configurations establishes one connection. A global connectivity theorem would need to handle every allowed configuration.

## 2. The precise graph problem

For a positive integer $m$, use the sites

$$
S_m=\{p\in\mathbb Z^3:\|p\|_\infty\le 2m,\ \|p\|_1\le 3m,\ 
p_1+p_2+p_3\equiv m\pmod 2\}.
$$

A step changes two coordinates by one unit each, with independent signs. All twelve steps are allowed when the endpoint lies in $S_m$. A walk can immediately reverse direction. Let $A$ be the unweighted adjacency matrix. Define

$$
w_0=\mathbf 1,\qquad w_{t+1}=Aw_t,\qquad
K(p)=\operatorname{sort}_{\downarrow}(|p_1|,|p_2|,|p_3|).
$$

The conjecture asks whether the first $t$ such that $w_t(p)=w_t(q)$ implies $K(p)=K(q)$ is always $D$. Only the integer at the final round is used. A history $(w_0,\ldots,w_D)$, a set of retained colors and a count of closed walks are different tests.

### What was already known

The recurrence has a long history. [Morgan (1965)](https://doi.org/10.1021/c160017a018) used iterated neighbor sums for molecular graphs. [Morris et al. (2023)](https://pure.mpg.de/pubman/item/item_3504681_3/component/file_3617573/22-0240.pdf) review the interpretation as walk counts by Razinger and Figueras. [Kriege (2022)](https://proceedings.neurips.cc/paper_files/paper/2022/file/7eed2822411dc37b3768ae04561caafa-Paper-Conference.pdf) relates walk information to color refinement. [Powers and Sulaiman (1982)](https://doi.org/10.1016/0024-3795(82)90104-5) study the walk partition. [Verbitsky and Zhukovskii](https://arxiv.org/abs/2312.03686) use three counts together on random graphs.

The physical geometry also has precedent. A [Cu–Co nanoparticle study](https://pmc.ncbi.nlm.nih.gov/articles/PMC11314349/) uses a truncated octahedron with 201 atoms, 948 nearest-neighbor pairs, 122 surface sites and the same degree distribution.

I searched for the precise family and depth under FCC, face-centered cubic, truncated octahedron, lattice walks, Morgan connectivity, vertex orbits, walk matrices, color refinement and walk partitions. I found no proof or counterexample for this precise formula for a single walk length. This is a literature-search result, with no claim of priority. A theorem under a different lattice parametrization could still apply.

## 3. The proofs

**How long can a site remain indistinguishable from the bulk?** Every word of length $t$ survives from an interior site $p$ exactly when

$$
\|p\|_\infty+t\le2m,\qquad \|p\|_1+2t\le3m.
$$

A step increases the two norms by at most one and two respectively. Outward steps attain the relevant rates. This gives the exact criterion for $w_t=12^t$ in `full_iff`.

For even $m$, the origin and $(1,1,0)$ tie through round $D-1$. For odd $m$, $(1,0,0)$ and $(1,1,1)$ do. The same pairs tie through every earlier round, including $m=1$ at round zero. At $D$ the only key achieving the maximum is $(m\bmod2,0,0)$. This proves the lower bound and identifies the central class.

**What can force strict separation?** For a sorted triple $p=(a,b,c)$ define $P(p)=(a,a+b,a+b+c)$. The main general comparison proved in Lean is

$$
p\ne q,\quad P(p)\le P(q)\text{ componentwise},\quad t\ge D
\quad\Longrightarrow\quad w_t(p)>w_t(q).
$$

This is a strict weak-majorization comparison. One-coordinate reflections handle steps toward the center. Balancing a pair of coordinates requires accounting for jumps that skip a comparison plane. A two-round induction controls those jumps. Chaining these operations gives the theorem. The proof files are `WalkAxis`, `WalkBalance` and `WalkOrder`.

**Exactly what remains?** If some prefix sums are larger and others smaller, call the two triples incomparable. The Lean theorem `conjecture_iff_crossing` proves that the original conjecture is equivalent to checking just those pairs at $D$. At $m=2$, 61 of 66 pairs are comparable. At $m=10$, 89,510 of 113,050 are comparable. The full finite certificates check all keys.

| Scale | Sites | Classes | First proposed round | Strongest check here |
|---:|---:|---:|---:|---|
| 1 | 38 | 3 | 1 | Lean |
| 2 | 201 | 12 | 3 | Lean |
| 3 | 586 | 24 | 4 | Lean |
| 5 | 2,406 | 79 | 7 | Lean |
| 10 | 17,561 | 476 | 15 | Lean |
| 20 | 134,121 | 3,201 | 30 | Exhaustive computation |
| 100 | 16,150,601 | 346,001 | 150 | Exhaustive computation |
| 200 | 128,601,201 | 2,717,001 | 300 | Exhaustive computation |

The independent C++ scan tests every positive scale through 200. It reduces each sum modulo $2^{61}-1$. Equal integers always have equal residues, so distinct residues certify unequal integer counts. A modular tie would require a separate exact test. The implementation is outside the Lean kernel. Python independently checks all scales through 40 with arbitrary-precision integers and compares every site at every round with a direct full-graph calculation through scale 5.

**Why the graph interpretation is rigorous.** The Lean theorem `count_iff_orbit` proves that at any separating round, equal counts are equivalent to a graph automorphism carrying one vertex to the other. Its proof uses that any adjacency-preserving bijection preserves the counts and that signed coordinate permutations can carry either site to its sorted representative. This yields the full vertex orbit partition in each proved case. A numerical orbit partition alone does not determine the size of the automorphism group.

## 4. A failed shortcut and the next proof target

At $m=4$ the keys $(5,3,0)$ and $(6,0,0)$ have prefix sums $(5,8,8)$ and $(6,6,6)$. They are incomparable. Lean verifies this change in their count ordering.

| Round | $(5,3,0)$ | $(6,0,0)$ | First minus second |
|---:|---:|---:|---:|
| 4 | 19,073 | 19,068 | 5 |
| 5 | 215,879 | 216,624 | −745 |

The proposed round here is six. This example defeats an approach based on preserving the sign of the first difference. It leaves the conjecture intact.

The accompanying project included three **informal mathematical arguments** for independent scrutiny, as research notes (earlier release; not in this repository). The history argument compares the earliest exits through square and hexagonal faces, with a separate calculation for a tied first exit. It gives a proposed proof for the full vector of counts. The restricted scalar argument compares sites for which neither can reach a square face in time to exit. The group argument reconstructs an automorphism from its effect on the center. These arguments were outside the Lean modules in that release.

A useful quantitative bound for the interior argument is $\max_i |p_i|\le (m+(m\bmod 2))/2$. Starting in this region, a length-$D$ walk cannot step through any coordinate wall.

A focused next scalar target is the incomparable case in which exactly one of the two sites can cross a square face by $D$. Separate the contributions of the six coordinate walls and the eight signed-sum walls. Use the interior calculation on one side and bound how much overlap with the coordinate exit events can change the other side. Sign changes like the one above make it essential to test the actual terminal round. An all-scale separation proof or a single exact collision there would decide the remaining question.

## 5. A practical result from reversing the question

Suppose sites are missing from the ideal 201-site graph. Delete those vertices and only their incident edges. Count the total number of length-$t$ walks starting anywhere in the remaining graph $G-X$,

$$T_t(X)=\mathbf 1^\mathsf{T} A_{G-X}^t\mathbf 1.$$

The test uses a single global integer. It does not require the missing vertices to be marked in the remaining graph. The following results are exact Python and C++ computations outside Lean.

| Missing sites | Possibilities | Classes under signed permutations | Number of distinct totals by round, starting at 1 | First complete round |
|---|---:|---:|---|---:|
| One | 201 | 12 | 5, 10, 12 | 3 |
| Two, unordered | 20,100 | 534 | 12, 114, 253, 371, 459, 516, 529, 534 | 8 |

For example, a vacancy at the origin or at $(1,1,0)$ leaves 1,872 one-step walks and 18,504 two-step walks in both cases. The three-step totals are **186,192** and **186,298**. The total on the intact graph is 192,768.

For pairs, even knowing both individual site classes and their squared distance yields only 474 different labels. The eight-step total detects the remaining distinctions. Python explicitly enumerates the 48 signed permutations, partitions the pairs, checks the class count by Burnside's lemma and computes one graph per class. A second implementation builds the graph from step directions and checks every deletion individually. All 546 totals across the two tests and their multiplicities agree. Distinct totals also certify that no additional graph automorphism could merge two of these classes.

This is a way to recognize an idealized defect from a contact graph and to reduce duplicate calculations. Physical vacancies can induce relaxation, bonding changes or chemical effects. Those require separate models. In the original release two lookup files (historical; not in this repository) gave the complete lookup tables.
