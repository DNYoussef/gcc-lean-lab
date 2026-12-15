# Sources and evidence

## Input boundary

This part extends the GrossmanKatz and Synergetics Lean libraries, which are in this repository under `parts/gk` and `parts/synergetics`. The 1.0.0 release carried copies of the `GrossmanKatz/` and `Synergetics/` modules its proofs need, compared byte for byte with the archives listed below. In this repository those copies are not duplicated: CrossMath imports the modules of the two other parts, and every copy was checked to be byte-identical to the file it is replaced by.

| Supplied archive | Archive SHA-256 | Imported modules |
|---|---|---:|
| GrossmanKatzLean.zip | `7576e703466709869a8f5d1f39d9ff3ec7fee319f8ddaa21e8d5f5ee5c8a623c` | 9 |
| SynergeticsLean_0.2.0.zip | `8a359e9c064696fc83bc5bbf7523daaa0360b57aefc33ed0ecbf307b2d86f6c7` | 11 |

The GK library's definitions of `Scale`, `HasD`, `geometric`, `power`, `Means.weighted` and `Weight.integral` are used directly. The Synergetics definitions of `relativeVolume`, `hull`, `edgeSq`, `Dissection`, `Boundary.closedTriangles`, `Shells.Mesh` and `Lattice.shell` are also used directly. The standalone GK transcription and the FCC walk symmetry theorem are not separate dependencies. No unproved conclusion from the research maps, the supplementary topology note or the narrative reviews is imported.

The guide to Synergetics and its research review give geometric conventions and research context. The ledger below uses the identifiers of the Synergetics claim ledger, kept in `parts/synergetics/ledger/status.tsv`. Its older project statuses have not been edited. These entries describe the new scope relative to that ledger. The status of any compound claim may remain partial.

| Source identifiers | Added result | Limitation |
|---|---|---|
| syn1_01-C3 | `Bridges.relative_scale` and `Bridges.volume_hasD` give cubic scaling directly on measurable volume in three dimensions | The derivative requires a positive finite real volume. The dimension numerology in the same ledger row is outside the theorem |
| syn1_01-C29, syn1_02-C32, syn2_02-C9, explainer_02-C36 | `Frequency.secant_limit`, `Cluster.actual`, `Cluster.lattice_polynomial`, `Centering.central` | Positive-frequency shells and a separate singleton at the center |
| syn1_05-C22 | `Euler.icosa_ve` and `Struts.distinction` separate equal labelled counts from geometry | No assertion that geodesic subdivisions are FCC lattice embeddings |
| syn1_10-C1, explainer_03-C4 | `Solids.hierarchy`, `Icosa.relative_volume`, `Bridges.S3_measured` | The conventions for each region are specified in the guide |
| syn1_02-C15, explainer_03-C5 | `Obstruction.no_flag_count`, `Obstruction.no_rational_dissection`, `Obstruction.no_fcc_dissection` | Equal reference edge, finite dissections, stated convexity and compactness assumptions |
| syn1_03-C15 | `Rigidity.reference_count` | The six internal constraints are independent rows. The other six dimensions are ambient rigid motions |
| syn1_02-C16, explainer_02-C62 | `Rigidity.cube_internal`, `Rigidity.min_braces`, `Rigidity.braced_rigid` | The cube and its specified diagonals. The broader octahedron assertion is separate |
| syn1_06-C39, syn1_11-C39, explainer_01-C1 | `Rigidity.triangle_rigid_iff`, `Rigidity.polygon_internal`, `Rigidity.rhombus_changes` | Infinitesimal analysis in the plane, and a separate actual motion of rhombi |
| syn1_06-C40 | `Rigidity.rigid_sphere_counts`, `Euler.rigidity_response`, `Struts.regular_rigid` | The counting argument supplies a necessary condition. The icosahedron sufficiency proof uses its geometry |

## Reading references

These references identify the mathematical models and context. A link is not a proof dependency. The public types and the compiled proof terms set the exact scope. None of the references is a claim of priority for the particular proofs, counterexamples or connections in this package.

| Branch | Reference and use |
|---|---|
| Maslov limit | [Litvinov on Maslov dequantization](https://arxiv.org/abs/math/0507014). Compare the limiting operations with [mathlib's tropical definition](https://github.com/leanprover-community/mathlib4/blob/v4.28.0/Mathlib/Algebra/Tropical/Basic.lean) |
| Rigidity | [Whiteley, Rigidity and Scene Analysis](https://personal.utdallas.edu/~besp/rigid/Whiteley_Chapter.pdf), §60.1, for first-order bar equations |
| Conway | [mathlib's dyadic surreal construction](https://github.com/leanprover-community/mathlib4/blob/v4.28.0/Mathlib/SetTheory/Surreal/Dyadic.lean). The infinitesimal is an explicit numerical pre-game cut |
| Marks and graphs | [Kauffman, Arithmetic in the Form](https://homepages.math.uic.edu/~kauffman/ArithForm.pdf) and [Peirce's logic](https://plato.stanford.edu/entries/peirce-logic/). Compare the conventions for blank, juxtaposition and cut |
| Grassmann and Hestenes | [Hestenes on geometric algebra](https://doi.org/10.1119/1.1522700). The implementation uses mathlib's exterior and Clifford algebras |
| Summability | [Candelpergher, Ramanujan Summation of Divergent Series](https://doi.org/10.1007/978-3-319-63630-6), for the interval beginning at 1. [mathlib's special values](https://github.com/leanprover-community/mathlib4/blob/v4.28.0/Mathlib/NumberTheory/LSeries/HurwitzZetaValues.lean) supply the analytic zeta identity |
| Creative telescoping | [Petkovšek, Wilf and Zeilberger, A=B](https://sites.math.rutgers.edu/~zeilberg/AeqB.pdf#page=131), chapter 7 |
| de Branges spaces | [Some Applications of Spaces of Entire Functions](https://doi.org/10.4153/CJM-1963-058-1). The Lean structure explicitly assumes continuous evaluation at every point |
| Bieberbach | [de Branges, A proof of the Bieberbach conjecture](https://doi.org/10.1007/BF02392821), [Rosenthal's account](https://probability.ca/jeff/ftpdir/bieb.pdf) and [Koepf and Schmersau on the weight functions](https://arxiv.org/abs/math/9603217). The certificate tables are finite rational calculations |
| Thom | [McLachlan and Offen](https://arxiv.org/pdf/1710.09991#page=4) for the elementary normal forms. The source states the precise equivalence relation used |
| Fractal differentiation | [Parvate and Gangal](https://arxiv.org/pdf/math-ph/0310047), especially the staircase variable and derivative. This project fixes one concrete staircase |
| Penrose | [Atiyah, Dunajski and Mason](https://doi.org/10.1098/rspa.2017.0530) for the twistor incidence setting |
| Rule 110 | [Cook, Universality in Elementary Cellular Automata](https://wpmedia.wolfram.com/sites/13/2018/02/15-1-1.pdf) and [A Concrete View of Rule 110 Computation](https://arxiv.org/abs/0906.3248). The NOR observation and its finite-support truncation are checked directly against the update rule |
| Univalence | [Homotopy Type Theory](https://homotopytypetheory.org/book/), §2.10. The comparison separates Lean equality from a groupoid in which paths are natural isomorphisms |

## Disputed material

The four cases in [Watch.lean](../CrossMath/Watch.lean) isolate specific mathematical implications. They do not attribute the test hypotheses to an author as a complete statement of their work.

* The comparison of leading terms follows [Scholze and Stix, §1.3, equations (1.4)–(1.6)](https://www.math.uni-bonn.de/people/scholze/WhyABCisStillaConjecture.pdf). Read alongside [Mochizuki's response](https://www.kurims.kyoto-u.ac.jp/~motizuki/Cmt2018-05.pdf). The formalization neither models the full IUT comparison nor chooses between the two readings.
* [Nottale on scale relativity](https://people-lux.obspm.fr/nottale/arA%26A327.pdf) motivates a test of whether metric singularity alone selects dimension two.
* [El Naschie's dimension discussion](https://www.sciencedirect.com/science/article/abs/pii/S0960077908003482) motivates a test with the usual Hausdorff dimension and an explicit four-dimensional ambient space.
* [Adams on physical and ethereal spaces](https://projectcognition.com/wp-content/uploads/2023/05/Physical-and-Ethereal-Spaces-by-George-Adams.pdf) motivates the distinction between projective duality and a recovered Euclidean metric.
