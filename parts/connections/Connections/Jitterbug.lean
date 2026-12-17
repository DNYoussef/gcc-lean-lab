import Connections.Jitterbug.Motion
import Connections.Jitterbug.NonOverlap

/-!
# Jitterbug (plan item 2.6)

* `Motion` (W4): Fuller's jitterbug as an explicit continuous motion of the CrossMath
  cuboctahedral 24-bar frame, all bar lengths constant, through the regular icosahedron
  to the octahedron.
* `NonOverlap` (W5): for `t` in `[0, 1]`, the 66 pairwise non-overlap inequalities (balls of
  diameter equal to the bar length) hold along the path exactly up to and including the
  icosahedron; the twelve sites stay distinct until the octahedron. The bar frame continues to the octahedron. At
  every parameter in `[0, 1]` after the icosahedron, the balls of bar-length diameter overlap at all six
  brace pairs, so hard spheres can follow this path only as far as the icosahedron.
-/
