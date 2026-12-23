> Historical snapshot of release 0.1.0. Its build commands, Lean version, audit figures and file references are from the Lean 4.19 release. Files it mentions under tools/, research/, external/ and exports/, the verification records and the full claim ledger (ledger/MERGED.md, ledger/MERGED-status.tsv) are not in this repository; ledger/status.tsv keeps the identifiers, section numbers, status and theorem names. The current Lean 4.28 build is described in [README.md](README.md).

# Synergetics in Lean

**Foundations, release 0.1.0 · Lean 4.19.0 · Mathlib 4.19.0**

The first question is what it takes to enclose space. A collection of four distinct points has six unordered pairs, even when all four points lie on the same sheet of paper. Enclosure needs an extra condition. In three dimensions their convex hull has nonempty interior exactly when they are affinely independent. The project proves that distinction and constructs a regular tetrahedron that attains the minimum.

The project then uses that tetrahedron as a volume unit. It proves the A-module and Mite dissections as equalities of sets with disjoint interiors. It also derives the close-packed shell count directly from the face-centered cubic lattice.

## Run the proofs

With Lean's toolchain manager installed, run these commands in the folder containing `lakefile.toml`. The first run needs network access to obtain the pinned dependencies.

```sh
lake exe cache get
lake --wfail build
lake env lean Examples.lean
lake env lean Audit.lean
```

The original release also had a combined Python check of the ledger and the single-file export (historical; the script and export are not in this repository). The proofs require only Lean and Mathlib.

In a new Lean file in the project, start with the following.

```lean
import Synergetics
open Synergetics

#check minimum_enclosure
#check simplex_encloses_iff
#check tv_eq_volume_ratio
#check Flags.subdivision
#check Mite.dissection
#check Lattice.region_whole
#check Lattice.distance_count
#print axioms Synergetics.Lattice.distance_count

example : (Lattice.shell 3).ncard = 92 := by
  exact Lattice.shell_count (f := 3) (by decide)
```

The single-file edition contains the same declarations. Open it by itself in a Mathlib 4.19.0 project. Importing the modular library into that file would redeclare the same names.

## Reading order

All theorem names below are under `Synergetics`. Each row points to a concrete question the proof answers.

| Step | Module | Main results |
|---|---|---|
| 1 | Relations | `pair_count` counts two-element subsets. `more_pairs_iff` finds the threshold of four. `tetrahedral_formula` sums triangular layers. |
| 2 | Space | `minimum_enclosure` gives the dimension-plus-one lower bound. `simplex_encloses_iff` characterizes equality. `reference_encloses` proves attainability. |
| 3 | Boundary | `Boundary.double_count` counts triangle-edge incidences twice. `polyhedral_bounds` derives the three minima from Euler and incidence bounds. `polygon_deficit` derives the angular deficit. |
| 4 | Tetravolume | `reference_regular`, `tv_eq_volume_ratio` and `scale_tv` check the unit, the Lebesgue volume interpretation and cubic scaling. |
| 5 | Lattice | `Lattice.fcc_whole` gives whole tetravolumes. `Lattice.mixed_quarters` and `Lattice.sharp_quarter` give the best denominator after adjoining cell centers. |
| 6 | Dissection, Flags, Orientation | `certify` turns a compact cover with the correct volume sum into a dissection. `Flags.subdivision` verifies 24 chambers. `Flags.twelve_each` counts their two orientations. |
| 7 | Mite | `Mite.identify_A` and `Mite.dissection` identify the two A chambers and the third B piece. `Mite.volumes` computes their sizes. |
| 8 | Consequences | `enclosing_pairs` counts distinct sites. `dissection_sum` and `Lattice.region_whole` carry the lattice result to a region with a certified decomposition. |
| 9 | Shells, FCCShell, Distance | `Shells.mesh_count` counts nodes by feature. `Lattice.shell_count` counts integer sites independently. `Lattice.shell_iff_shortest` proves that the boundary agrees with graph distance. |

## How the geometry works

### From an event to an enclosure

A direct relationship is a two-element subset. Its count is $n(n-1)/2$. The theorem does not assert that a connected network needs a link between every pair. A four-point enclosure has at least six such pairs. The tetrahedral boundary separately realizes four vertices, six edges, four triangular faces, twelve face corners and three unordered pairs of opposite edges.

The general boundary results assume Euler characteristic two. For triangular faces sharing each edge twice, $3F=2E$ follows by counting incidences. Together with $V+F=E+2$, this gives $F=2(V-2)$ and $E=3(V-2)$. For polygons the code counts each face's angle sum as $180(k-2)$ degrees for $k$ sides. Under the stated edge-incidence hypothesis the total deficit is 720 degrees.

The triangular bipyramid has five vertices, nine edges and six triangular faces. Its face-angle sum is $1{,}080$ degrees and its deficit is $5(360)-1{,}080=720$ degrees. Its six explicit faces and the two incidences per edge are checked in Lean. For the triangulated counts, divisibility of the angle sum by 720 is equivalent to an even vertex count.

### Units and the two lattices

The four reference vertices are $(1,0,0)$, $(0,1,0)$, $(0,0,1)$ and $(1,1,1)$. These lie on an odd-sum translate of the even-sum lattice. The code divides the raw Euclidean squared length by two to make all six reference edges unit length. The ambient function space supplies topology and Lebesgue measure. Euclidean squared length is explicit in `edgeSq`.

The volume proof maps a common coordinate simplex to each four-point hull. Translation invariance and determinant scaling cancel the common simplex measure. Lean checks positivity of the denominator, including the nonempty interior argument. This yields

$$
\frac{\operatorname{vol}(\operatorname{conv}\{a,b,c,d\})}
{\operatorname{vol}(\text{reference tetrahedron})}
=\frac{|\det(b-a,c-a,d-a)|}{2}.
$$

For integer sites with even coordinate sum, replacing the third component by half the coordinate sum removes a factor of two from the determinant. The original determinant is therefore even. The larger model permits all integer triples and triples whose three fractional parts are each one half. In this enlarged lattice one face and the centroid $(1/2,1/2,1/2)$ of the whole reference tetrahedron enclose exactly one quarter of a unit.

### From a tetrahedron to the A and B pieces

An ordering of the four vertices selects a vertex, an edge midpoint, a face center and the tetrahedral center. There are 24 orderings. Sorting a point's barycentric weights puts it into at least one of these chambers. A determinant calculation gives each chamber one twenty-fourth of the parent's volume. Compactness, coverage and equality of total volume rule out overlapping interiors. Degenerate parents are allowed and have zero volume. The 12–12 orientation count is for the regular reference tetrahedron.

For the Mite, fix $(1,0,0)$ and $(1/2,1/2,0)$ as one edge. Along the opposite edge $P(t)=(t,t,t)$, the three consecutive intervals are $[0,1/6]$, $[1/6,1/3]$ and $[1/3,1/2]$. The first is the B piece under the explainer's lid construction. The other two are flags of regular tetrahedra on opposite sides of the shared face. Each volume is $1/24$, giving a Mite of $1/8$. If a Coupler consists of eight such Mites, its volume is 1. The value 4 in §1006.41 is incompatible at that scale.

### From sites to shell counts

The radius-$f$ solid satisfies $\max(|x|,|y|,|z|)\le f$ and $|x|+|y|+|z|\le2f$. Restrict to even coordinate sum and take sites on the boundary. For $f>0$ the two caps have $(f+1)^2$ sites each. Each of the $2f-1$ other heights has four half-open quadrants with $f$ sites each. The proof uses explicit coordinate maps and counts their images without duplication.

$$
2(f+1)^2+4f(2f-1)=10f^2+2.
$$

A neighbor step has normalized squared length one. Each step changes a coordinate by at most one and the sum of absolute coordinates by at most two. Moving two coordinates toward the origin, with a parity adjustment when needed, reaches the preceding shell. These bounds and this construction prove the shortest-path characterization. At zero only the origin occurs.

| Frequency | Shell | Total including the center |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 12 | 13 |
| 2 | 42 | 55 |
| 3 | 92 | 147 |
| 4 | 162 | 309 |

## Source record and limits

In the original release the full claim ledger (historical; not in this repository, because it quotes the books) had 826 records from *Synergetics*, 308 from *Synergetics 2* and 197 from *A Fuller Explanation*. Its 1,331 identifiers match the supplied INDEX. The combined registers group two readings into 4,339 groups. The last two index chunks of each Fuller volume add 76 ledger records absent from those groups. These counts describe overlapping sources and must not be added together.

At release 0.1.0, 59 entries had a specific connection to that release and 1,272 were Unmapped. In this repository, open `ledger/status.tsv` and filter the status column; each row keeps the claim identifier, the source location where one is recorded, the status and the theorem names. The scope column named in the table below is in `ledger/targets.tsv`, keyed by the same claim identifiers (its `ids` column). Several source records repeat a single mathematical statement. One record may also contain unrelated assertions.

| Status | Meaning |
|---|---|
| Proved | The mathematical statement in the scope column has a proof. |
| Scoped, Conditional, Partial | Read the model, hypotheses or subclaim in the scope column. |
| Definition, Hypothesis | A convention is fixed or a premise is used explicitly. |
| Correction, Clarified, Counterexample | The scope column records the repair or the witness against the stated generalization. |
| Unmapped | This release makes no determination. |

`ledger/targets.tsv` lists the ledger identifiers each result addresses, with its status, theorem names and scope. The script that regenerated the original status table, and the reader and lead verdicts it kept, are historical and not in this repository.

The project uses the supplied ledgers as textual evidence. It does not independently authenticate the books' printed pages. Euler's formula for arbitrary embedded polyhedra, general triangulation of lattice polytopes, a tiling of space by Mites, physical rigidity and the universal kissing-number bound remain outside this release. A useful next geometric goal is to prove the cube, octahedron, rhombic dodecahedron and vector-equilibrium volumes from certified hull decompositions with explicit scales.
