# A finite entropy estimate for the resistance comparison

This branch formalizes part of research/resistance/COUPLING.md. It uses
the squared positive field convention for entropy. It does not assume
that a maximizer exists.

## What the three modules establish

1. In Score.lean take any finite probability space, including atoms of
   weight zero. Suppose F and G take values in the same interval with
   strictly positive lower endpoint a and upper endpoint b. Then the
   absolute difference of entropies of their squares is at most twice
   (b-a) times the root mean squared difference between them. The theorem
   transport states the squared version. The constant depends on the
   interval width, so a common positive shift does not increase the bound.
   The entropy itself can change under a shift.
2. For a field U along the straight interpolation, write m for its
   weighted mean square. The key estimate controls the weighted mean
   square of U times log(U squared divided by m) by (b-a) squared.
   The pointwise hyperbolic sine comparison and the interval bound on
   squared values yield this estimate. The mean value theorem and
   Cauchy-Schwarz then give transport.
3. Collapse.lean proves the small-contrast estimate for the endpoint
   distribution and combines it with the ordinary two-point bound.
   Split.lean splits each vertex with its own Bernoulli weight. This
   preserves field entropy. The auxiliary endpoint variable has the
   desired two-point law even if its two numerical values agree.
   A bound on its squared error at each vertex and a bound on their
   weighted sum supply the cost test in from_vertices.

The conclusion of from_vertices is exactly UniformNetwork.Estimates.
For a nonempty spine apply UniformNetwork.pointwise with the positive
two-point multiplier and the stated lower comparison on the ordinary
multiplier. The original graph theorem does not need a duplicate proof.

## Still needed for the particular tree construction

Supply the tree geometry and conductances, finite path estimates, vertex
counts and split weights producing left mass 1/1024. Verify the aggregate
error budget at the intended depths, the ordinary multiplier estimates
and the two-point multiplier assumptions. Prove the growth and limiting
claims for the actual family. None follows solely from this certificate.

Use Lean 4.28 and the [archive inputs](../README.md#studies-that-still-require-archive-sources).
From the repository root, start `lake env powershell.exe -NoProfile` and point
`$out` at the fresh build directory containing EdgeRemainder and PathFloor.
Stop if any command fails.

    $env:LEAN_PATH = $out + [IO.Path]::PathSeparator + $env:LEAN_PATH
    lean -o "$out/UniformNetwork.olean" research/resistance/UniformNetwork.lean
    lean -o "$out/Score.olean" research/coupling/Score.lean
    lean -o "$out/Collapse.olean" research/coupling/Collapse.lean
    lean research/coupling/Split.lean
