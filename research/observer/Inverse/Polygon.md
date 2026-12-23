# Finite polygon perimeter

The [proof](Polygon.lean) imports SpatialLimits and reuses PlanarCost.edge_integral.
It formalizes a finite polygon case of the classical Cauchy projection
formula. Background and attribution are available at
[Wolfram MathWorld](https://mathworld.wolfram.com/CauchysPerimeterFormula.html).

Read [Polygon.lean](Polygon.lean) in this order.

1. The side definition orients a nonzero segment so all reader positions
   are on its left or on the line. All collinear positions must lie
   between its endpoints. The theorem side_iff_face identifies the full
   convex hull contact set with this segment for endpoints in the input.
2. The proof of support selects a line across a projection cut by maximizing
   the smallest slope from a left point to a right point. The proof of
   unique excludes two distinct forward sides crossing that cut. A
   half-open interval assigns a cut through a vertex to one side.
3. Theorem side_projection adds forward and backward projected lengths.
   Theorem polygon_cauchy integrates in angle to recover the side lengths.
   A finite set of positions removes duplicates. A collinear hull counts
   its segment in both directions. A single point contributes zero.
4. Theorems polygon_cost and assisted_polygon_cost apply this result to
   the existing locality and per-cut assistance hypotheses respectively.
   Neither proves an attainable schedule. The geometry is Euclidean input.

The boundary length here is the polygonal sum of maximal supporting
segments. The file does not compare it with Hausdorff measure or a curve
parametrization. It does not treat arbitrary smooth convex bodies.

See [the build and audit instructions](README.md#verification).
