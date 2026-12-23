> Historical snapshot from before 0.5.0. For current proof status see [the latest results](RESULTS.md). Its build commands, Lean version, audit figures and file references are from the Lean 4.19 release. Files it mentions under tools/, research/, external/ and exports/, the verification records and the full claim ledger (ledger/MERGED.md, ledger/MERGED-status.tsv) are not in this repository; ledger/status.tsv keeps the identifiers, section numbers, status and theorem names. The current Lean 4.28 build is described in [README.md](README.md).

# Fuller’s geometry in Lean

**Synergetics 0.4.0 · Topics 15–22 · 15 December 2026**

The most direct correction to Fuller comes from counting actual connected regions on the sphere. **Nine** octahedral mirror circles cut the sphere into **48** regions. The larger grid of **25** great circles perpendicular to the cuboctahedral feature directions gives **336** regions. Both numbers follow from the same fundamental chamber. The sixteen extra circles cut each of the original chambers into seven pieces.

The strongest extremal result in this release is the exact **eight-dimensional kissing number of 240**. An explicit construction and an upper bound for arbitrary configurations meet. The equality case leads to a symmetry theorem. Two ordered pairs of outer centers have the same separation exactly when a distance-preserving permutation carries one pair to the other.

The project includes a source index, `ledger/Theorems.tsv`, and worked Lean uses in `FullerExamples.lean`. Names below are relative to `Synergetics`. The references identify background and attribution. All results claimed as checked here have proofs in the package.

## What was established

| Topic | Lean result | Boundary of the result |
|---|---|---|
| 15. Coxeter | 48-element signed permutation group, FCC orbit test and three exact spherical region counts | A concrete realization of the mirrors. No general classification of finite reflection groups |
| 16. Connelly and Whiteley | Rank and stress theorems, triangle and polygon results, tetrahedron, braced cube, universal rigidity example | Infinitesimal, second-order and universal rigidity are different properties |
| 17. Caspar–Klug, Goldberg and fullerenes | Triangular lattice arithmetic, defect counts, ideal shell counts and a checked C₆₀ incidence graph | The counting theorem assumes an appropriate triangulated sphere. Physical assembly and bond energetics are outside it |
| 18. Hales and Viazovska | FCC and E₈ sphere packings and cell volume ratios, exact eight-dimensional kissing theorem, conditional global bound in 3D and finite Fourier bounds | The two unrestricted global density theorems are external results |
| 19. Foams and tilings | Kelvin polyhedral space filling, A15 adjacency, Penrose nonperiodicity, Hat substitution and period obstructions | Surface minimization and the geometric forcing of all Hat tilings remain outside the project |
| 20. Origami | A two-point fold for cubics, a folded disc, a triangular net of the A module | Ideal sheet geometry with no assertion of a continuous collision-free motion |
| 21. Wildberger | Five principal laws over ordered fields, spherical identities and an actual volume formula | Spreads do not distinguish supplementary angles |
| 22. Ungar | Möbius gyrogroup, real scalar multiplication, geodesics and Einstein velocities | Two real dimensions in the unit disc, with speed limit one |

## 15. Symmetry and great circles

Three reflections act by swapping adjacent coordinates and changing a coordinate sign. Their pairwise products have orders 3, 4 and 2. They generate all 48 signed coordinate permutations. Every orbit meets the closed chamber $x\ge y\ge z\ge0$ in one point. A point on a mirror may have a nontrivial stabilizer.

The old graph proof now has a geometric interpretation. For every positive scale $m$ and every pair of sites in the finite FCC truncated octahedron, these are equivalent.

1. All local walk counts agree through $\lfloor 3m/2\rfloor$.
2. An automorphism of the unlabelled graph maps one site to the other.
3. A signed coordinate permutation maps one site to the other.

The third condition applies to the specified pair of vertices. Equality of the two orbit partitions alone does not identify every graph automorphism as a single global signed permutation.

| Great-circle arrangement | Normals up to sign | Connected regions |
|---|---|---:|
| Octahedral mirrors, B₃ | Three coordinate axes and six face diagonals | 48 |
| Icosahedral mirrors, H₃ | Three axes and twelve cyclic signed choices of $(\varphi+1,\varphi,1)$ | 120 |
| Cuboctahedral feature grid | B₃ plus four body diagonals and twelve directions of type $(2,1,1)$ | 336 |

Here $\varphi=(1+\sqrt5)/2$. For H₃, fifteen sign patterns are realizable inside each open octant. In the 25-circle grid, four circles pass through six of the twelve FCC directions each, three through four directions each, and eighteen through two each. The proofs connect sign patterns to topological components by paths obtained from normalized line segments.

**Proofs.** `Coxeter.generators`, `Coxeter.fundamental`, `Coxeter.graph_iff_signed`, `Coxeter.mirror_components`, `Coxeter.grid_components` and `H3.regions_count`. The ledger records the correction to `syn1_04-C25`. For reflection-group background see [Roe Goodman, Alice through Looking Glass after Looking Glass](https://sites.math.rutgers.edu/~goodman/pub/mirrors.pdf).

## 16. What “stable” means

An edge $ij$ of a bar framework constrains the first derivative of its squared length. Dropping a factor of two gives the linear equation

$$
(p_i-p_j)\cdot(u_i-u_j)=0.
$$

The project proves this by expanding the squared distance under a displacement. Rank–nullity and a dual space of stresses give the Maxwell–Calladine count. The dimensions below refer to the linearized system.

| Framework | Velocity coordinates | Independent bar constraints | Internal motions after rigid motions |
|---|---:|---:|---:|
| Noncollinear planar triangle | 6 | 3 | 0 |
| Planar $n$-cycle with no straight corner | $2n$ | $n$ | $n-3$ |
| Nondegenerate tetrahedron | 12 | 6 | 0 |
| The same tetrahedron with any one bar removed | 12 | 5 | 1 |
| Unit cube with edge bars | 24 | 12 | 6 |
| Unit cube with six specified face diagonals | 24 | 18 | 0 |

The cube argument proves minimality. Any choice of fewer than six extra bars leaves a nontrivial infinitesimal motion. The six diagonals joining alternate corners suffice. For a tetrahedron, the six remaining rigid motions consist of three translations and three rotations. Positive and negative senses use the same vector-space dimensions.

**A diagnostic example.** Take $(0,0),(1,0),(2,0),(0,1)$ and the five bars $10,21,20,30,23$. The middle site on the horizontal side has an infinitesimal vertical flex. Its equilibrium stress has scalar energy $(x_0-2x_1+x_2)^2$. Lean shows that the flex cannot continue to second order. It also proves universal rigidity. In any Euclidean target dimension, keeping these five bar lengths forces all pairwise distances. This is why a first-order flex alone cannot be reported as a physical mechanism.

**Proofs.** `Rigidity.polygon_dimensions`, `triangle_rigid`, `tetra_dimensions`, `five_bars`, `cube_brace_minimum`, `braced_cube_rigid`, `prestress_second_order`, `universal_of_stress` and `midpoint_universal` in the same namespace. See [Connelly and Whiteley, Second-order rigidity and prestress stability for tensegrity frameworks](https://connellytensegrity.com/pdf/10.1137_S0895480192229236.pdf). The implementation uses bilateral bars.

## 17. One surface count, two dual descriptions

Use two unit vectors at 60 degrees as a triangular lattice basis. For nonnegative integers $h,k$, the displacement $(h,k)$ and its 60-degree rotation $(-k,h+k)$ form two columns. Their determinant equals the squared length of the first vector. When the vector is nonzero, this is the index of the sublattice they span.

$$
T=h^2+hk+k^2.
$$

For nonnegative integer pairs $(h,k)$ and $(u,v)$ with $hv\le ku$, `Goldberg.composition` represents the product of their squared lengths by $(h(u+v)+kv,ku-hv)$. Otherwise interchange the two pairs (`Goldberg.multiplicative`). The only possible residues of $T$ modulo three are zero and one. A separate descent proof excludes $2T$ whenever $T$ is a positive index. At $k=0$ and positive frequency $h$, the old FCC shell count is exactly $10T+2$. The shell at frequency zero consists of the origin alone.

For a closed triangular incidence complex with Euler characteristic two, let $d_v$ count incident triangles. The proof counts incidences twice and derives

$$
\sum_v(6-d_v)=12.
$$

If the allowed valences are 5, 6 and 7, this gives $N_5=12+N_7$. If only 5 and 6 occur and the triangulation has $20T$ triangles, the resulting numbers are as follows.

| Object | Count | At $(h,k)=(1,1)$ |
|---|---:|---:|
| Triangles or dual cage vertices | $20T$ | 60 |
| Edges or dual bonds | $30T$ | 90 |
| Five-valent sites or dual pentagons | $12$ | 12 |
| Six-valent sites or dual hexagons | $10(T-1)$ | 20 |
| Face corners in the ideal quasi-equivalence count | $60T$ | 180 |

The $60T$ count and the $20T$ atom count describe different objects. The Lean result does not assert that every real capsid follows the ideal model or that every index has a particular geometric realization.

The file `Buckyball.lean` additionally encodes a connected trivalent graph. Every site has three distinct neighbors. The proof matches the 180 directed bonds bijectively with the oriented sides of 12 simple pentagonal and 20 simple hexagonal cycles, including consistency at each vertex. This is a check of explicit finite data for C₆₀.

**Proofs.** `Goldberg.class_I`, `curvature`, `pentagon_excess`, `counts` and the `Buckyball` theorems `all_bonds`, `unique_side`, `connected`, `closed_faces`, `simple_faces`. See [Schein and Gayed on Goldberg polyhedra](https://pmc.ncbi.nlm.nih.gov/articles/PMC3939887/) and [the Caspar–Klug counting framework](https://pmc.ncbi.nlm.nih.gov/articles/PMC2884239/).

## 18. Local contacts and global packing

In the project’s raw coordinates the nearest-neighbor distance is $\sqrt2$, so balls have radius $\sqrt2/2$. The proofs establish disjoint open balls, exact nearest-neighbor counts, unique half-open fundamental cells and ordinary Lebesgue volume ratios.

| Packing | Contacts at each lattice site | Fundamental volume | Ball volume divided by cell volume |
|---|---:|---:|---:|
| FCC in three dimensions | 12 | 2 | $\pi/(3\sqrt2)$ |
| E₈ in eight dimensions | 240 | 1 | $\pi^4/384$ |

For E₈, doubling coordinates gives an integer lattice. All entries have the same parity and the sum is divisible by four. The shortest nonzero vectors have squared norm eight in these doubled coordinates. There are 112 with two nonzero entries $\pm2$ and 128 with eight entries $\pm1$ of allowed parity.

### Exact kissing theorem

For every center $c$, positive radius $r$ and natural number $n$, `Packing.kissing_number_eight` proves

$$
\left(\exists p_1,\ldots,p_n\in\mathbb R^8,\quad
\|p_i-c\|=2r,\quad \|p_i-p_j\|\ge 2r\text{ for }i\ne j\right)
\quad\Longleftrightarrow\quad n\le240.
$$

The upper bound applies to arbitrary positions. Normalize the directions to unit vectors. Their pairwise dot products are at most $1/2$. The test polynomial

$$
F(t)=1680(t+1)(2t+1)^2t^2(2t-1)
$$

is nonpositive on $[-1,1/2]$. Positive semidefinite polynomial kernels through degree six give a lower bound of $126n^2$ on the sum over all ordered pairs. The diagonal contributes $30240n$, giving $n\le240$. The kernel proof proceeds by dimension induction and polynomial identities.

At equality, the proof forces the following distribution **at each point of every optimal configuration**.

| Dot product with other directions | $-1$ | $-1/2$ | $0$ | $1/2$ |
|---|---:|---:|---:|---:|
| Number | 1 | 56 | 126 | 56 |

The set is closed under antipodes and reflections in its own root directions. For an arbitrary unit test vector the normalized second, fourth and sixth projection moments are $1/8$, $3/80$ and $1/64$. All odd moments vanish. Two distinct nonopposite directions have 60 common orthogonal directions if the pair is orthogonal and 72 otherwise.

The eight-dimensional kissing theorem is classical, due independently to Levenshtein and to Odlyzko and Sloane. See [Cohn’s kissing-number table and references](https://cohn.mit.edu/kissing-numbers/). These proofs verify the mathematics locally in this project.

### The symmetry of the contact graph

Here is a consequence of the packing argument that connects back to the earlier graph work. In any optimal arrangement, label the 240 outer centers $u_i$. Choose two ordered pairs $(a,i)$ and $(b,j)$. Then

$$
\|u_a-u_i\|=\|u_b-u_j\|
\quad\Longleftrightarrow\quad
\begin{gathered}
\text{There is a permutation preserving every distance}\\
\text{and taking }a\text{ to }b\text{ and }i\text{ to }j.
\end{gathered}
$$

In particular, once the first label is fixed, the remaining 239 labels fall into exactly four orbits. Their sizes follow from the table of dot products above. For unit-radius spheres, the center separations and counts are

| Separation | Other outer centers | Interpretation |
|---|---:|---|
| $2$ | 56 | Tangent neighbors |
| $2\sqrt{2}$ | 126 | Perpendicular directions |
| $2\sqrt{3}$ | 56 | Negatives of tangent directions |
| $4$ | 1 | Opposite direction |

Each outer sphere touches 56 other outer spheres. Counting each such contact twice gives $240\cdot56/2=6{,}720$ unordered contacts in the outer shell. There are another 240 contacts with the center. The theorem concerns Euclidean distances. It makes no assumption that shortest-path distance in the unweighted contact graph recovers every Euclidean distance.

**How the proof works.** A positive mixed fourth moment supplies a direction pairing nontrivially with both of two given directions. Reflection closure then gives transitivity on individual directions. To move the second member of a pair while fixing the first, a reflection in the difference of two adjacent roots exchanges those roots. This reflection fixes any root with equal inner products against both. Negating the reflection through the first root's perpendicular plane supplies another symmetry fixing the first root.

The exceptional case consists of three mutually perpendicular directions. Among the 126 roots perpendicular to the first one, exactly 60 are also perpendicular to the second and exactly 60 to the third. The union of those two groups has at most 120 members. At least six roots remain that can serve as intermediate steps while keeping the first member of the pair fixed.

The proof in `ContactSymmetry.lean` takes only optimality as input. Its main statements are `RationalTrig.Kissing.optimal_pair_orbits`, `Packing.optimal_contact_pairs`, `Packing.optimal_contact_graph` and `Packing.outer_edge_count`. Three checked examples appear in `ContactExamples.lean`, including the total of 6,960 contacts with the central sphere included.

**Prior work.** [Bannai and Sloane](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DC891B62D2C6DE939B3FAAD16EF91B75/S0008414X00032521a.pdf/div-class-title-uniqueness-of-certain-spherical-codes-div.pdf) proved the uniqueness of the optimal eight-dimensional configuration up to isometry. [Winter and van Luijk, Proposition 6](https://link.springer.com/article/10.1007/s00373-021-02315-8) prove the corresponding pair transitivity for E₈ roots under the Weyl group. Together these results already yield the symmetry conclusion. The Lean proof here derives it directly from moments and reflections, without formalizing or invoking the uniqueness theorem.

### What the density results require

In three dimensions `Packing.ScoreCertificate.fcc_density_bound` proves the global upper bound for a packing supplied with a local certificate. The certificate includes disjoint measurable cells of uniformly bounded extent, finite local neighborhoods, antisymmetric volume transfers with bounded budgets and corrected cell volume at least two at every site. Internal transfers cancel. A finite-radius boundary estimate vanishes relative to volume, giving the upper limit $\pi/(3\sqrt2)$. Constructing such certificates for all relevant packings is a separate and difficult geometric problem.

`FourierPacking` proves a finite Fourier bound, a slack identity and equality conditions. Its binary specializations certify optimal minimum-distance-four code sizes of 8 at length 7 and 16 at length 8. The continuous Fourier estimates and special functions in Viazovska’s density proof are outside this calculation.

For the local-to-global strategy see [Hales, Lemma 1.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v162-n3-p01.pdf). For the unrestricted theorems see [Hales and collaborators, A formal proof of the Kepler conjecture](https://arxiv.org/abs/1501.02155), [Cohn–Elkies](https://arxiv.org/abs/math/0110009), [Viazovska](https://arxiv.org/abs/1603.04246) and the [separate E₈ Lean formalization](https://arxiv.org/abs/2604.23468) with its [source code](https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean). That formalization is an independent project with its own dependencies.

## 19. Foams and nonperiodic tilings

### A common cell for two different lattices

Let the centers of a body-centered cubic lattice have conventional cube side $4r$. Lean proves that the Voronoi cell at the origin consists exactly of the points satisfying

$$
\max_i |x_i|\le 2r,\qquad |x_1|+|x_2|+|x_3|\le 3r.
$$

The argument checks all competing centers, then finds a nearest one by rounding in each of the two cubic cosets. Translated cells cover all of three-space. Their interiors are disjoint. At positive integer $r=m$, the integer points of coordinate-sum parity $m$ give exactly the FCC graph’s vertex set. This explains how one model can have a BCC cell and FCC sites. The older graph theorem applies directly to this sample.

For the A15 model, the eight representatives repeat with period four in each coordinate. The neighbor calculation tests every offset of positive squared length at most six and proves there are no qualifying offsets outside the search box. Lean checks local link data, with a neighbor standing for a dual face and common neighbors counting its sides.

| Cell type in this incidence model | Cells per period | Five-sided links per cell | Six-sided links per cell |
|---|---:|---:|---:|
| 12 neighbors | 2 | 12 | 0 |
| 14 neighbors | 6 | 12 | 2 |

There are 108 face incidences per period, a mean of 13.5 per cell. This does not establish that the cutoff graph is a particular equal-volume weighted Voronoi decomposition, that its curved interfaces obey Plateau’s laws, or that it beats another structure in area. Those are separate geometric and variational questions. See [the distinction between polyhedral models and relaxed foams](https://www.pnas.org/content/pnas/116/47/23480.full.pdf) and [the A15 and Kelvin comparison](https://pmc.ncbi.nlm.nih.gov/articles/PMC6613078/).

**Proofs.** `Kelvin.cell_iff`, `Kelvin.tiling`, `Kelvin.inside_iff`, `Kelvin.classify`, `Foams.complete`, `Foams.dual_links` and `Foams.motif_totals`.

### Penrose and Hat

**Penrose.** In the cut-and-project model, an integer lift has one physical projection using $\varphi$ and one internal projection using its algebraic conjugate. The first determines the second even though lifts need not be unique. A translation period would give an infinite arithmetic progression inside a bounded internal window. Its step must vanish. Conjugacy then forces the physical translation to vanish too.

The explicit window uses heights 1–4 of the closed five-dimensional unit cube. The set is unbounded. It contains points $((2+3\varphi)^n,0)$ for every natural number $n$ in the chosen oblique coordinates. The proof is a theorem about point sets, with an explicit boundary convention. It does not derive a rhomb tiling from this boundary convention or prove the matching rules for all Penrose tilings.

**Hat.** Three separate calculations are available.

- Let $H_n,T_n,P_n,F_n$ count individual Hat tiles in the respective H, T, P and F metatiles after $n$ inflations. The initial counts are $(4,1,2,2)$. If $(x_n,y_n)$ are the thick and thin rhomb counts starting from $(1,0)$ under the Penrose substitution $(x,y)\mapsto (2x+y,x+y)$, then $H_n=x_{n+1}^2$ and $T_n=x_n^2$. The first counts of Hats inside H are 4, 25, 169 and 1,156. This is an arithmetic correspondence between the two substitutions.
- A geometric step from the Hat paper uses the same quadratic form as the Goldberg calculation. If $a^2+ab+b^2$ is even, both coordinates are even and the norm is divisible by four. Descent rules out a factor of two between two nonzero triangular lattice norms. Lean also proves the strip-balance and linear-map identities that produce the contradiction when the specified chevron and comet period data are given.
- A general hierarchy lemma rules out a nonzero period if deterministic translation-equivariant marker rules always produce a nonempty set of increasingly separated markers. It states precisely which recognition and separation hypotheses a geometric argument must supply.

Two steps remain to formalize in this package. One is to construct an entire Hat tiling. The other is to show that every admissible tiling forces the needed structure. The published Hat theorem has already settled aperiodicity.

**Proofs.** `Penrose.bounded_window`, `Penrose.aperiodic`, `Penrose.unbounded`, `Inflation.square_population`, `Inflation.hierarchical_aperiodicity`, `Hat.obstruction` and `Hat.no_hat_period`. See [a five-dimensional Penrose construction](https://arxiv.org/abs/0710.3845), [Smith, Myers, Kaplan and Goodman-Strauss, especially Section 3](https://arxiv.org/abs/2303.10798) and [Schirmann and collaborators, supplement equations 1-4 and Figure S2](https://www.felixflicker.com/pdf/papers/FLICKER45.pdf).

## 20. Which folding claims survive?

**Creases.** Reflection across an arbitrary nondegenerate crease is an involutive isometry with the specified fixed line. The corresponding one-sided fold is nonexpanding. In the two-point construction the first marked point is $((c-a)/2,0)$ and the second is $(0,(1-b)/2)$. Requiring their reflected images to lie on $y=1$ and $x=c$ respectively forces a nonvertical crease $y=sx+t$ satisfying

$$
s^3+as^2+bs+c=0,\qquad
t=\frac{1+s^2-s(c-a)}2.
$$

Lean checks both directions. An explicit case gives a positive cube root of two. See the [Beloch fold](https://mathworld.wolfram.com/BelochFold.html) and [Alperin and Lang](https://antonleykin.math.gatech.edu/math6122spr12/PROJECTS/Origami%20Axioms...%20Alperin-Lang.pdf).

**Circle.** The three diameters use $x=y$, $x=0$ and $y=0$. One explicit folding sequence sends $(x,y)$ to $(|\max(x,y)|,|\min(x,y)|)$. It maps the disc onto the quarter-disc, preserves distances on each of six sectors, and gives four preimages at every target point with positive unequal coordinates. The proof models the final flat packet and its panels.

**A module.** Four triangles cover one large planar triangle and have disjoint interiors. Each panel matches a face of the previously constructed A module of tetravolume $1/24$. Every point of each closed panel corresponds to a point of the matching spatial face and conversely. The chosen drawing scale multiplies normalized squared distances by 24. Layer order, collision avoidance, and a general impossibility claim for B-module nets are outside the proof.

**Proofs.** `Origami.o6_all_creases`, `Origami.cube_doubling`, `Origami.Circle.packet_image`, `Origami.Circle.four_layers`, `Origami.Net.sheet_partition`, `Origami.Net.disjoint_panels`, `Origami.Net.face_matches` and `Origami.Net.metric_correspondence`.

## 21. Rational trigonometry

Write $Q(u)=u\cdot u$ and, on two nonzero arms,

$$
s(u,v)=1-\frac{(u\cdot v)^2}{Q(u)Q(v)}.
$$

These are quadrance and spread. The five principal laws in `RationalTrig` are `triple_quad`, `pythagoras`, `spread_law`, `cross_law` and `triple_spread`. Ordered-field proofs allow rational input throughout and also cover real coordinates. The spherical version uses spreads of tangent directions. It includes spherical Pythagoras, a spread law, a cross law and a squared-sine Napier identity.

**A bridge to the earlier volume proof.** Given only the six normalized squared edge lengths of a realized tetrahedron, form the Gram matrix of the three vectors from a common vertex. Its diagonal entries are twice the corresponding normalized squared lengths and its off-diagonal entries are $Q_{ij}+Q_{ik}-Q_{jk}$ in the project’s edge units. The determinant is four times the square of the actual volume ratio to the reference tetrahedron. This works at degeneracy as well. In the reference tetrahedron the face spread is $3/4$ and the dihedral spread is $8/9$.

Use `RationalTrig.six_edges_measure`, `reference_spreads` and `rational_345`. See [Wildberger on rational trigonometry](https://arxiv.org/abs/0806.3481).

## 22. Gyrovector spaces and velocity addition

The open complex unit disc has addition

$$
a\oplus b=\frac{a+b}{1+\overline a b}.
$$

Lean verifies closure, identity, inverses, cancellation, both gyroassociative laws, gyrocommutativity, the loop law and the isometric automorphism property of gyrations. Ordinary associativity holds on a particular triple exactly when the first two vectors have zero oriented area or the third vector is zero.

Along each radius, scalar multiplication multiplies the rapidity $\operatorname{artanh}|a|$ and maps back by $\tanh$. The metric is $d(a,b)=2\operatorname{artanh}|(-a)\oplus b|$. It satisfies the triangle inequality and is invariant under left translations. For the implemented geodesic,

$$
d(\gamma_{a,b}(s),\gamma_{a,b}(t))=|t-s|\,d(a,b).
$$

The coordinate change $a\mapsto 2\otimes a$ has inverse $a\mapsto \frac12\otimes a$. Lean verifies that the coordinate change turns Möbius addition into Einstein velocity addition and derives the explicit velocity formula with speed limit one.

**Proofs.** `Gyro.associative_iff`, `Gyro.scale_add`, `Gyro.distance_triangle`, `Gyro.geodesic_dist`, `Gyro.einstein_double` and `Gyro.einstein_val`. See [Ungar on Möbius and Einstein addition](https://arxiv.org/abs/1303.4785).

## Verification and reuse

The project compiles with Lean and Mathlib 4.19.0. It has 78 modules, including 33 added for these topics, and all 45 earlier modules are unchanged. All 60 examples passed. The audit followed the dependencies of 2,735 theorem declarations, including generated ones, and found exactly `propext`, `Classical.choice` and `Quot.sound`. The index includes 810 public theorems, of which 513 are in the new modules. All index names were resolved in Lean.

In the original release the check was `lake exe cache get` followed by a Python verification script (historical; not in this repository). In this repository build with `lake build Synergetics` from the repository root. After building, the following short file displays the exact type and logical dependencies of the ordered-pair theorem.

```lean
import Synergetics
#check Synergetics.Packing.optimal_contact_pairs
#print axioms Synergetics.Packing.optimal_contact_pairs
```

## Research directions supported by these proofs

| Direction | A concrete next test |
|---|---|
| Symmetry and defects | Use the verified chamber representatives to reduce exhaustive defect searches. The previous unweighted single-count and general two-vacancy conjectures remain unresolved |
| Rigidity and folding | Assemble the panel hinges into a one-parameter family and test rigidity and nonintersection throughout the motion |
| Discrete materials | Compare the certified dimensions of the ideal cube and the same graph with different braces. Introduce stiffness data separately if predicting mechanical response |
| Packing and coding | Use the equality conditions and common-orthogonality counts as constraints when classifying extremal spherical codes |
| Foams | Derive the A15 face graph from explicit weighted bisectors, then compare equal-volume interfaces in an independent variational model |

These are proposed uses. The proofs apply to the mathematical models stated above.
