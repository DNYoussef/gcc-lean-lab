# How far does a shared formula take us?

One pair of models uses exactly the same operation. In another pair, the
same local rates can give different averages. The difference matters when
we try to carry a conclusion from one subject to another.

## Three examples

- [Counting repeated reports](Matching%20equations/RepeatedReports.lean).
  The smooth maximum in two libraries has the same definition. With a
  positive smoothing parameter, copying a report raises the score. The
  theorem `pooled` recovers the score of one copy per class when the
  exact copy groups are known. The theorem cannot identify the groups.
- [Local slopes and interval averages](Matching%20equations/CommonScale.lean).
  Multiply both weights in a derivative by the same positive continuous
  function. Every local rate stays fixed. For a smooth path with varying
  local rate, `gradient_range` still permits every interval gradient
  strictly between the extremes, even at fixed total input mass.
- [Four readings](Shtukas%20and%20Tensor%20Geometry/FourCorners.lean).
  The result depends on a specified distance inequality. The proof works
  with the numbers it assigns. It does not construct a geometric space
  that realizes the distances.

For related calculations, see [grouping by recorded values](Adelic%20Evidence/GroupedRecords.lean)
and [nested readings](Shtukas%20and%20Tensor%20Geometry/NestedDistance.lean).
These finite models give no proof of a number theory conjecture.

## Check the sources

Use [the companion proof check](../README.md#reproduce-the-proof-checks)
with the lab's pinned Lean and Mathlib. For a manual build, treat Adelic
Evidence, Matching equations and Shtukas and Tensor Geometry as separate
Lean source roots. Compile in import order. Endpoint in the last directory
needs GroupedRecords from Adelic Evidence on its object search path.

These files import modules from the lab's GrossmanKatz, Synergetics,
CrossMath, Connections, FullerResearch and ObserverResearch libraries.
