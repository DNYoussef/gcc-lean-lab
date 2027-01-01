# CrossMath 1.0.0

## Grossman–Katz, Fuller and twelve further branches of mathematics

**Lean 4.28.0 . Mathlib v4.28.0 . part of gcc-lean-lab (`lean_lib CrossMath`, source in `parts/crossmath`)**

A cross-field collection connecting the GrossmanKatz and Synergetics parts of this repository to
other areas (Maslov limits, rigidity, Conway games, Laws of Form, Clifford algebra, creative
telescoping, de Branges spaces, Rule 110), plus `Observations`, a set of finite certificates and
obstructions described in [docs/Observations.md](docs/Observations.md). Each module states its
scope and hypotheses. References identify context and claim no priority. The code was written
with AI assistance; the Lean kernel check is the evidence.

The most useful crossover is an exact test for what survives a change of coordinates. The frequency law of a mesh records its Euler characteristic. The log derivative of a positive sum of powers records the mean of its exponents. The next derivative records their variance. These results work together, yet the same shell counts can still describe two solids of different volume and different first-order rigidity.

The project adds **587 named public theorems** and **280 other named public declarations** in 37 topic modules. It imports modules of the GrossmanKatz and Synergetics parts of this repository. The index counts explicitly named public source entries once each. It excludes the imported libraries, private proofs, generated declarations and examples.

## Start here

The `lake build CrossMath` target includes both `CrossMath` and `Observations` in `lakefile.toml`.
To build all default targets before running the checks, use these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean parts/crossmath/Audit.lean
lake env lean parts/crossmath/Examples.lean
```

In a Lean file inside the project, try these declarations first.

```lean
import CrossMath

#check CrossMath.Maslov.gk_limit
#check CrossMath.Leading.maslov_ties
#check CrossMath.Struts.distinction
#check CrossMath.Euler.rigidity_response
#check CrossMath.Response.decoded_response
#check CrossMath.Covariance.two_readings
#check CrossMath.Cluster.exact_correction
#check CrossMath.Ratios.forced_midpoint
#check CrossMath.Rule110.finite_gate
#print axioms CrossMath.Obstruction.no_common_unit
```

Source and scope notes are in [docs/Sources.md](docs/Sources.md). Short names below omit the common `CrossMath.` prefix.

## The result to inspect first

At every positive frequency $F$, the icosahedral and cuboctahedral meshes each have $10F^2+2$ labelled sites. The natural edge frames of their two base solids behave differently.

| Base frame | Joints | Bars | Internal infinitesimal modes | Volume in reference tetrahedra |
|---|---:|---:|---:|---:|
| Regular icosahedron | 12 | 30 | 0 | $5(3+\sqrt 5)/\sqrt2$ |
| Cuboctahedron | 12 | 24 | 6 | 20 |
| Same cuboctahedron with one diagonal on each square | 12 | 30 | 0 | 20 |

The all-frequency statement concerns counts. The rigidity statement concerns the three displayed base frames. This comparison disproves any rule that would recover the volume or the first-order rigidity of these frames from the count sequence alone.

Lean checks the entire family of frames with cyclic coordinates $(0,\pm1,\pm t)$ at a common scale for $t>1/2$. The proof subtracts a rigid motion, fixes six velocity components and uses 113 polynomial elimination steps. With all 30 bars the rigidity rank is 30, leaving just six rigid motions. Removing the same six bars leaves exactly six internal modes. The parameter is $x=2t-1$ in the source.

At $t=1$, Lean matches the twelve positions to the first FCC shell and verifies all nearest-neighbor contacts. The last six bars are face diagonals. At $t=\varphi$ the rescaled points match the measured icosahedron, and the edge set equals the edge set computed from its exposed faces. The rank comparison allows lengths to vary. Section 8 describes a separate rescaling that keeps the 24 original bar lengths fixed.

**Proofs** include `Struts.pinned`, `Struts.full_rank`, `Struts.internal`, `Struts.first_shell`, `Struts.all_contacts`, `Struts.all_edges`, `Struts.regular_rank`, `Struts.ve_internal`, `Struts.ve_diagonals` and `Struts.distinction`. The source files are `Struts.lean`, `FrameMotion.lean` and `Endpoints.lean`.

## 1. Units, length and volume

For a positive unit $u$, set $U_u(x)=x/u$. A ratio survives this change. Transported addition still uses ordinary numerical addition, while transported multiplication is $x y u$. The extra factor prevents accidentally changing the unit twice. In the exponential generator, addition becomes multiplication. The code takes a genuine finite dissection into compact convex pieces and proves

$$
e^{V(K)}=\prod_i e^{V(K_i)}.
$$

Here $V$ is the volume in reference tetrahedra. The two ways of encoding measurements are kept distinct. For example, converting an already encoded tetrahedral number back through its unit and then into the exponential scale exponentiates the original raw measure.

| Measured region | Coordinate convention | Volume in reference tetrahedra |
|---|---|---:|
| Reference tetrahedron | Raw edge $\sqrt 2$ | 1 |
| Cube | Raw side 1, face diagonal $\sqrt 2$ | 3 |
| Octahedron | $\sum_i \lvert x_i\rvert\le 1$ | 4 |
| Rhombic dodecahedron | $\lvert x_i\rvert+\lvert x_j\rvert\le 1$ for distinct axes | 6 |
| Regular icosahedron | Edge matched to the reference tetrahedron | $5(3+\sqrt 5)/\sqrt 2\approx18.5123$ |
| Cuboctahedron or vector equilibrium | $\max_i\lvert x_i\rvert\le1$ and $\sum_i \lvert x_i\rvert\le2$ | 20 |

The cube convention matters. Giving every entry the same edge length would change the cube's row. The measured reference tetrahedron has raw Lebesgue volume $1/3$. Dilating the raw coordinates by $\sqrt2$ gives the edge-2 convention and the conversion factor $S_3=3\sqrt2/4$.

**Proofs** include `Units.product_of_dissection`, `Solids.hierarchy`, `Icosa.boundary_solid`, `Icosa.relative_volume` and `Bridges.S3_measured`. The blade of a tetrahedron reproduces its signed determinant and hence its unsigned measured volume. The square of the triangle's Clifford bivector is the scalar $-4A^2$. See `Grassmann.edgeBlade_measure`, `Bridges.blade_volume` and `Bridges.bivector_area`.

## 2. How the growth laws fit together

For $x>0$ and $f(x)>0$ write

$$
E_f(x)=\frac{d\log f}{d\log x}=\frac{x f'(x)}{f(x)}.
$$

**Convention.** The supplied Lean library stores the bigeometric derivative as the positive number $\exp(E_f)$. Its logarithm is the elasticity. A constant decoded derivative $p$ everywhere is equivalent to $f(x)=Cx^p$ with $C>0$. Multiplying either axis by a positive constant preserves the derivative at the corresponding point. Moving the zero of frequency can change it.

Lean derives exponent 2 from Heron's area and exponent 3 from Haar measure for every region of finite, strictly positive volume in the source coordinates. Thus the icosahedron has a provably irrational volume ratio and an exactly integral scaling exponent.

### Shells, topology and rigidity

At positive integer frequency $F$, an edge contributes $F-1$ internal points. A triangle contributes $\binom{F-1}{2}$ and a square contributes $(F-1)^2$. For $V$ vertices, $e$ edges, $T$ triangles and $Q$ squares the resulting count is

$$
N(F)=AF^2+BF+\chi,\qquad
A=T/2+Q,\quad B=e-3T/2-2Q,\quad \chi=V-e+T+Q.
$$

For a genuine mesh where each edge meets one or two faces, $2B$ counts the boundary edges. Lean proves the polynomial identity for the supplied labelled mesh and the vanishing of $B$ from $2e=3T+4Q$. The topological interpretation assumes those counts describe a cell decomposition.

| Observable | Exact identity | Scope |
|---|---|---|
| Three initial counts | $3N(1)-3N(2)+N(3)=\chi$ | All such mesh polynomials |
| Two counts | $4N(F)-N(2F)=3\chi$ | Closed incidence law |
| One count and its local log slope | $N(F)(2-E_N(F))=BF+2\chi$ | Positive region of the polynomial |
| Rigidity rank | $\operatorname{rank}R=3VE_N(1)/2$ | Infinitesimally rigid spherical framework under the stated Euler and incidence bounds |

For a closed mesh, positive $\chi$ puts the elasticity below 2. Zero gives exactly 2. Negative $\chi$ puts it above 2 wherever the count is positive. The derivative uses the polynomial at real frequencies. The two integer tests avoid every choice of interpolation.

For the actual FCC lattice the first three positive shells give $12,42,92$. The first test returns $36-126+92=2$ and the second returns $4\cdot12-42=6=3\chi$. The source's center is one site. Extrapolating the shell polynomial to zero gives two, so the central site needs a separate clause.

The equal-count example is especially informative. The icosahedral and cuboctahedral meshes have the same $A=10$, $B=0$ and $\chi=2$. Every labelled subdivision count agrees. Their measured volumes differ. This rules out recovering volume from that entire sequence alone.

**Proofs** include `Euler.mesh_polynomial`, `Euler.defect`, `Euler.sign`, `Euler.two_counts`, `Euler.three_counts`, `Euler.fcc_doubling`, `Euler.icosa_ve` and `Euler.rigidity_response`.

### Why the shell exponent moves

For a finite nonempty sum $f(x)=\sum_i e^{c_i}x^{p_i}$ write $t=\log x$ and $w_i=e^{c_i+p_it}$. Then

$$
E_f=\frac{\sum_i w_i p_i}{\sum_i w_i},\qquad
\frac{d E_f}{dt}=\frac{\sum_i w_i(p_i-E_f)^2}{\sum_i w_i}.
$$

Every weight is positive. Each term in the variance numerator is nonnegative, and their sum is positive exactly when the exponents are not all equal. Two distinct exponents force strictly increasing elasticity. Conversely, constant elasticity $p$ means every summand already has exponent $p$. For $N(F)=10F^2+2$, exponents 2 and 0 give

$$
E_N(F)=\frac{20F^2}{10F^2+2},\quad
2-E_N(F)=\frac{4}{10F^2+2},\quad
\frac{d E_N}{d\log F}=E_N(2-E_N).
$$

The slope at $F=1$ is $5/3$. The adjacent integer log secant is strictly between $E_N(n)$ and 2 at each $n\ge1$ and tends to 2. The variance proof also explains why the result need not hold for signed sums.

**Proofs** include `Dominance.mixture_hasD`, `Response.decoded_response`, `Response.strict`, `Response.constant_iff`, `Response.shell_response` and `Frequency.secant_limit`.

### Maslov's limit retains more than the maximum

Using the positive part of the supplied signed power generator and ordinary logarithms gives

$$
x\oplus_h y=h\log(e^{x/h}+e^{y/h}),\qquad x\otimes_h y=x+y,
\quad h>0.
$$

The difference from $\max(x,y)$ lies in $[0,h\log2]$, with the upper bound attained at a tie. For $m$ inputs the bound is $h\log m$. Every finite expression built from these two operations converges to its max-plus evaluation. A sign reversal maps the answer into mathlib's min-plus convention. No invertible GK generator itself has globally idempotent addition.

The first correction remembers multiplicity. If $r$ terms attain the largest value $M$, Lean proves

$$
\lim_{h\downarrow0}
\frac{h\log\sum_i e^{p_i/h}-M}{h}=\log r.
$$

For weighted powers the dominant coefficients add. In particular, $\log N(n)-2\log n\to\log10$ for the actual integer shells. The tropical limit retains the exponent, the next order retains the coefficient, and the exact doubling difference recovers the constant.

**Proofs** include `Maslov.gk_limit`, `Maslov.Expr.limit_in_mathlib`, `Maslov.no_idempotent_scale`, `Leading.maslov_ties`, `Leading.intercept`, `Leading.exponent_limit` and `Leading.shell_leading_coefficient`.

### Filling the cluster

For each nonnegative integer $F$, let $C(F)$ count the lattice points with even coordinate sum inside the cuboctahedron dilated by $F$, including its boundary. Lean proves

$$
C(F)=\frac{10F^3+15F^2+11F+3}{3},\qquad
6C(F)-V(F\,\mathrm{VE})=30F^2+22F+6.
$$

Here $V$ uses tetrahedra. With raw Lebesgue volume the limiting density is $1/2$. At $F=3$ there are 147 sites. With $y=F+1/2$ the formula reduces to $C(F)=y(20y^2+7)/6$.

More generally the unique odd cubic of the form $u y^3+v y$ whose central difference equals $Ax^2+\chi$ is $P(y)=(A/3)y^3+(\chi-A/12)y$. Oddness and the difference equation already force $P(1/2)=\chi/2$. For a sphere this recovers the single central site. This is an algebraic explanation conditional on the chosen centering and symmetry.

The elasticities use the real polynomial extension of the count. For $y>0$, the elasticity with respect to $y$ is $3-14/(20y^2+7)$. For $F>0$, the elasticity with respect to $F$ is the centered value at $y=F+1/2$ multiplied by $F/(F+1/2)$. This gives an exact test of the difference between a unit change and an origin shift.

**Proofs** include `Cluster.actual`, `Cluster.lattice_polynomial`, `Cluster.exact_correction`, `Cluster.density`, `Centering.forced_center`, `Centering.unique_cubic`, `Centering.centered` and `Centering.unshifted`.

## 3. Which average fits a change of scale?

The two-point equal-weight Grossman–Katz mean in the exponential scale is $G(x,y)=\sqrt{xy}$. It is the unique positive midpoint with $G/x=y/G$. Setting $x=1$ and $y=\varphi+1$ characterizes the positive golden ratio. The conversion constant also satisfies $S_3=G(1,9/8)$.

A stronger characterization explains when that average is forced. Suppose $M$ is positive and symmetric on positive arguments, commutes with common positive scaling, and satisfies $M(1/x,1/y)=1/M(x,y)$. Apply scaling by $xy$ to the reciprocal pair. Then $M(y,x)=xy/M(x,y)$, so symmetry gives $M^2=xy$. No regularity assumption is needed. The arithmetic mean also commutes with common scaling. At 1 and 4 it gives $5/2$ while the geometric mean gives 2.

**Proofs** include `Units.midpoint_iff`, `Units.golden_characterization`, `Units.S3_midpoint`, `Ratios.forced_midpoint`, `Ratios.reciprocal_midpoint` and `Ratios.scale_alone`.

## 4. Irrationality, singularities and the limits of a coordinate change

The icosahedron is the convex hull of twelve explicitly given points. Lean verifies twenty supporting triangles, the full boundary, equal edge lengths, thirty edges and five incident faces at every vertex. A dissection into twenty pyramids gives the volume. Its square in reference units is $100+150\varphi$, hence irrational.

Any common positive unit preserves the ratio. At least one of the two numbers assigned to the reference tetrahedron and the equal-edge icosahedron is therefore irrational. The dissection result uses the reference tetrahedron as the volume unit. In that unit every finite dissection of this icosahedron into compact convex pieces includes a piece of irrational volume. In particular, no finite family of tetrahedra with all vertices on the specified FCC lattice can dissect it (`Obstruction.no_fcc_dissection`). Infinite decompositions and other size choices are separate questions.

For the function $x\mapsto1/x$, the lack of a finite punctured limit at zero survives transport of the input, output, function and limit. Keeping the written formula while changing the output scale can give a derivative under the harmonic convention. This changes the mathematical problem. The project makes no claim that Grossman and Katz promised to remove singularities.

### The rigidity test reveals a second failure mode

Let $L(t)$ be a bar's squared length along a linear motion. A differentiable readout $g$ with $g'(L(0))\ne0$ preserves the test $L'(0)=0$. Taking a logarithm is safe for positive lengths. The readout $r(t)=(L(t)-L(0))^3$ preserves the exact constraint $r(t)=0$ but has ordinary derivative zero for every velocity at the initial configuration. A concrete two-vertex example passes that test while changing length to first order.

Using the GK cubic output scale restores the distinction. The same readout now stores $(L'(0))^3$, whose decoded value is $L'(0)$. This is the difference between preserving an equation and preserving a linearization.

| Framework | Checked conclusion |
|---|---|
| Planar triangle | Infinitesimally rigid exactly when noncollinear |
| $n$ planar vertices and $n$ bars | At least $n-3$ internal infinitesimal degrees of freedom. The rhombus also has an explicit continuous flex |
| Reference tetrahedron | 12 velocity coordinates, rank 6, kernel dimension 6, and all kernel motions rigid |
| Cube | Six internal infinitesimal modes. At least six added bars are needed. One specified choice of six face diagonals suffices |
| Spherical counts | Under Euler and face-incidence assumptions, rigidity forces $3f=2m$ and rank $m=3n-6$. No converse for arbitrary realizations is assumed |

**Proofs** include `Obstruction.no_common_unit`, `Obstruction.no_rational_dissection`, `Units.harmonic_distinction`, `Covariance.sensor_iff`, `Covariance.spurious_flex`, `Covariance.two_readings`, `Rigidity.reference_count`, `Rigidity.braced_rigid` and `Rigidity.rigid_sphere_counts`.

## 5. Fractional counting and weighted calculus

If feature $i$ has $m_i>0$ owners, each incidence receives weight $1/m_i$. Summing any feature signal recovers the unreplicated sum. Applying the same rule after decoding preserves every GK sample mean. On a cube grid the eight sign triples carry $1/8$ each. On the measured icosahedron the 60 vertex incidences carry $1/5$ and the 60 edge incidences carry $1/2$. Hence $60/5-60/2+20=2$.

For a positive continuous density $w_i$, splitting it into $m_i$ copies of $w_i/m_i$ preserves total integrals and leaves the normalized average unchanged wherever the intended average is defined. This proves the common accounting identity. A singular staircase such as the Cantor function has a separate mass calculus. Its plateaus prevent representation by a strictly positive continuous density, even on the Cantor support.

**Proofs** include `Sharing.conserve`, `Sharing.incidence_mean`, `Sharing.integral_conserve`, `Ratios.fractional_euler`, `Ratios.geometric_incidence`, `Ratios.profiles`, `Fractal.weighted_mass_FTC` and `Fractal.no_positive_density`.

## 6. Review of items 24–35

Every row points to checked declarations. The scope column separates a complete result for a specified model from a broader research program.

| Item | What Lean checks | Scope and entry points |
|---|---|---|
| 24 · Conway | Embeds the finite ordinals in mathlib's surreals, constructs $\omega$, gives a bounded set without a least upper bound, and constructs $\epsilon>0$ with $n\epsilon<1$ for every natural $n$ | Uses the actual surreal quotient. See `Conway.bounded_no_sup` and `Conway.tiny_infinitesimal` |
| 25 · Spencer-Brown and Kauffman | Calling, crossing, position, transposition, normalization of closed forms, compilation of every finite truth table, transfer of Boolean identities | Finite Boolean reading. See `Form.Closed.same_iff`, `Form.table_correct` and `Alpha.mark_transfer`. The four-colour claim is excluded |
| 26 · Peirce | Dual readings of cuts, soundness and completeness for the implemented propositional Alpha calculus, scoped Beta graphs, identity-line rules and a strict counterexample to reversing a split | `Alpha.proof_iff` and `Beta.split_strict`. Full first-order graphical completeness remains outside this implementation |
| 27 · Grassmann and Hestenes | Exterior products, determinant scaling, Clifford products, reflections, rotor action and area and volume identities for the actual source coordinates | `Grassmann.edgeBlade_measure`, `Geometric.reflect_sandwich`, `Geometric.rotor_action` |
| 28 · Ramanujan and Hardy | Grandi's series diverges ordinarily and has Cesàro and Abel value $1/2$. Every polynomial has a unique normalized polynomial antidifference value. Power values are compared with mathlib's continued zeta | `Divergence.polynomial_sum`, `Divergence.power_shift`, `Divergence.power_zeta`. The function class and normalization interval are explicit |
| 29 · Zeilberger | Generates an affine candidate from samples, checks its finite-difference identity for every index, controls both endpoints and proves $\sum_k\binom nk^2=\binom{2n}n$ | A reusable telescoping lemma and one certified worked example. See `WZ.guess_eq`, `WZ.certificate`, `WZ.squares` |
| 30 · de Branges | Hilbert-space axioms, reproducing kernels and an affine entire-function space. Separately, the Lebedev–Milin estimate, the flow identity as a sum of squares, monotonicity, the coefficient implication, extremal equalities and the Koebe model | The construction of the flow from every normalized univalent function and a uniform all-order positivity proof remain open here. See the breakdown below. No Riemann claim is used |
| 31 · Thom | Polynomial normalizations for degrees 3–6, exactly five homogeneous real binary cubic classes up to invertible linear substitution and nonzero output scaling, $D_4$ and a specified $D_5$ family, and the complete real cusp phase diagram | `Thom.binary_cubic_unique` and `Thom.cusp_phase`. General smooth-germ classification requires further determinacy and versality arguments |
| 32 · Mandelbrot and fractal calculus | Builds the Cantor staircase by uniform convergence, proves the mass-coordinate derivative is 1 at every Cantor point, ordinary finite slope fails at zero, and proves a weighted fundamental theorem | `Fractal.unit_slope`, `Fractal.no_finite_euclidean_slope`, `Fractal.gk_pullback`. No general identification with Hausdorff measure is assumed |
| 33 · Penrose | Finite tensor contraction, relabelling, trace, interchange and snake identities. Actual projective lines intersect exactly at null separation. Distinct null-separated events have exactly one common point | `Penrose.snake`, `Twistor.unique_common_iff_null`, `Twistor.light_cone`. This covers the stated flat model and diagram semantics |
| 34 · Rule 110 | Exact two-sided dynamics, travelling patterns, an unbounded family of collisions, a finite-input NOR gate and a two-tag to cyclic-tag simulation | `Rule110.annihilation`, `Rule110.finite_gate`, `Rule110.tables`, `Tag.simulate`, `Tag.transfer`. The full universality theorem remains open here |
| 35 · Voevodsky | Equality-to-equivalence for propositions, a criterion for Lean type loops, a Boolean obstruction and a positive model of invertible natural transport in all test contexts | `Univalence.propEquiv`, `Univalence.loop_iff`, `ContextPath.correspondence`. This one-groupoid model does not provide an internally univalent higher universe in Lean |

### Four details that affect the conclusions

**Summation.** For $R(x)-R(x+1)=x^n$, choose the polynomial $R$ with integral zero on $[a,a+1]$. Then $R(1)=\zeta(-n)+a^{n+1}/(n+1)$, with the real value embedded into the complex numbers for the zeta comparison. For $n=1$, $a=0$ gives $-1/12$ and $a=1$ gives $5/12$. The ordinary series diverges. The general change-of-origin theorem identifies the correction as the integral of the summand between the origins.

**Bieberbach.** The index $n$ in the code bounds $a_{n+1}$. The all-order implication `Bieberbach.Flow.bieberbach` requires the coefficient flow, acceptable weights and the exponential coefficient recurrence. The 55 exact polynomial rows cover orders 1 through 10. They discharge the weight conditions up through $a_{11}$ for functions with the requisite coefficient dynamics and recurrence. Positivity is proved for all positive real times. `Bieberbach.Weights.Table.extremal` forces the component squares to vanish at equality. The Koebe map is verified to be normalized, injective and holomorphic on the disk and sharp at every order. None of these finite tables supplies the missing analytic existence theorem.

**Cusp.** For $x^4/4+ax^2/2+bx$, write $D=4a^3+27b^2$. There are three distinct critical points for $D<0$, two on $D=0$ away from the origin, and one for $D>0$ or $(a,b)=(0,0)$. Here the count concerns distinct real points, without multiplicity.

**Rule 110.** Two choices of ether phase on opposite sides of a fixed strip of $14(n+1)$ cells encode the input bits. At time $12(n+1)+4$, cell $8(n+1)$ is their NOR. The finite tape agrees with the two-sided pattern only inside the necessary backward light cone. The truth-table compiler runs a fresh experiment at each gate. The separate tag-system result needs a Rule 110 implementation with a suitable observation map. Wiring and clocking a full cyclic-tag computation, with an effective encoding and decoding, are still missing.

## 7. Watch-list tests

These are precise tests of possible inferences. No result below establishes a blanket verdict about an author.

| Topic | Checked inference or obstruction | Boundary |
|---|---|---|
| Mochizuki and abc | In the two leading-term models considered by Scholze and Stix, retaining the $j^2$ weight yields an upper bound for $D/6$ when $\ell>3$. Dropping it leaves only $P\ge0$. The comparisons separate at $(\ell,D,P)=(5,60,1)$ | `Watch.LeadingTerms.distinct` checks the algebraic difference. It does not settle which comparison the arithmetic geometry permits, control the omitted errors or decide abc |
| Nottale | The real line with distance $\lvert x-y\rvert^{1/3}$ has Hausdorff dimension 3 and an everywhere divergent metric speed in the given parametrization | `Watch.Snowflake.singular_without_dimension_two` shows that these metric hypotheses alone do not force dimension 2. It supplies no physical model |
| El Naschie | A subset of ordinary four-dimensional real normed space cannot have Hausdorff dimension $4+\varphi^{-3}$ | `Watch.dimension_four_exclusion` fixes both the ambient metric and the meaning of dimension. A different ambient model requires its own statement |
| Counter-space | An invertible projective coordinate stretch with the reciprocal action on planes preserves incidence and the affine chart while changing a squared distance from 1 to 4 | `Watch.Duality.no_incidence_metric` excludes recovering that metric from those data alone. Point-plane duality remains valid |

## 8. What the results suggest

The strongest common principle is to specify exactly what is transported. For a complete change of coordinates, equations and the corresponding transported limits agree. Keeping an old derivative after changing the readout can erase a constraint. A singular limit can create a new operation such as idempotent maximum. A noninjective staircase can support a useful local calculus. These are mathematically different operations.

One concrete consequence is the equal-count pair proved in `Struts.distinction`. A full sequence of scale observations determines the three polynomial coefficients but can still leave the underlying geometry ambiguous. Edge incidences and coordinates resolve the rigidity question here. Supporting planes and a volume dissection resolve the measurement question.

The six internal modes counted by `Struts.ve_internal` are infinitesimal. A separate construction in `Observations/Motion.lean` gives a finite motion. The path `pose edgeD` takes the cuboctahedron at $x=1$ continuously to the regular icosahedron at $x=\sqrt{5}$ while keeping all 24 original bars at squared length 2 in raw coordinates (`Observations.Motion.paths`, `start`, `finish`, `bars24`). The six selected face diagonals shorten (`diagonal`, `diagonal_moves`).

The `Jitterbug` modules in Connections also give a continuous motion through the icosahedron to an octahedron. Exhibiting one path does not establish that every internal infinitesimal motion is tangent to a motion preserving those bars. The continuous rhombus motion is a separate planar example.

## Verification

The figures of 276 library modules and 12,726 safe kernel declarations below refer to the build before the Connections additions of 2026-12-16. See `parts/connections/Audit.lean` for the audit that includes the later modules.

Measured on the Lean 4.28 build (clean `lake build` of the repository, exit 0): the 59 modules of
this part (37 `CrossMath`, 22 `Observations`) compiled. `Observations.MomentUniqueness` and `CrossMath.FinitePoisson` were added later. `Audit.lean` walked 5,948 safe kernel
declarations from 121 project modules (this part plus the GrossmanKatz and Synergetics modules
it imports), rejected project axioms and unsafe public declarations, and found only `propext`,
`Classical.choice` and `Quot.sound`. Across the 276 library modules in the four new libraries, an axiom audit that imports all of them walked 12,726 safe kernel declarations and found only `propext`, `Classical.choice` and `Quot.sound`. The six standalone `Audit.lean` and `Examples.lean` files of the GrossmanKatz, Synergetics and CrossMath parts are not library modules; each was run separately with `lake env lean` and exited 0. The wider mathematical goals identified as
open in this guide are absent from the conclusions, or appear as explicit hypotheses.

