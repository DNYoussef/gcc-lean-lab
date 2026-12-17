import CrossMath.Endpoints

/-!
# The jitterbug: a finite motion of the cuboctahedral bar frame (plan item 2.6, W4)

Source: the project's private notes (not published). They ask whether the first-order
internal modes of the cuboctahedral bar frame extend to a finite motion that keeps every bar
length fixed, and they ask for Fuller's jitterbug path together with 66 non-overlap
inequalities along it.

CrossMath already proves that the 24-bar cuboctahedron `CrossMath.Struts.vectorEq` with bars
`CrossMath.Struts.unbraced`: by `ve_internal`, the velocity assignments that preserve the bar
lengths to first order form a six-dimensional space of internal modes (after quotienting out
rigid motions). Here we give one explicit finite motion of that same labelled frame, with all
24 bar lengths constant.

The vertices keep the cyclic shape of `CrossMath.Struts.frame`:
`(0, +-a, +-b)`, `(+-a, +-b, 0)`, `(+-b, 0, +-a)`, in the same vertex order. The 24 bars are the
edges of the 8 triangles (indexed by the eight sign choices for the three axes), and every bar
has squared length
`2 (a^2 - a b + b^2)`. Fuller's jitterbug keeps `a^2 - a b + b^2 = 1`:
`a = 1 - t` and `b = long a` for `t` in `[0, 1]`.

* `t = 0`: `a = b = 1`, exactly `CrossMath.Struts.vectorEq` (`jitter_zero`).
* `t = icoTime = 1 - sqrt 2 / 2`: exactly `CrossMath.Struts.regular`, the regular icosahedron
  (`jitter_ico`).
* `t = 1`: `a = 0, b = 1`; the six brace pairs of `CrossMath.Struts.bars` coincide and the
  twelve sites cover the six vertices `+-e_i` of a regular octahedron (`jitter_one_range`),
  whose convex hull is the CrossMath octahedron `CrossMath.Solids.oct 1` (`jitter_one_hull`).

Proved: continuity of the motion, constancy of all 24 bar lengths on `[0, 1]`, and the three
configuration identifications. Each triangle keeps its three side lengths, so it moves rigidly;
the rotation angle of each triangle is not computed here. The relation
between the path's tangent and the first-order modes is left open.

Idea of the argument. Each bar joins two sites such as `(0, a, b)` and `(a, b, 0)`. Subtracting
gives `(-a, a - b, b)`, whose squared coordinates add to `a^2 + (a - b)^2 + b^2 =
2 (a^2 - a b + b^2)`; a case check over all 24 bars (`config_bar`) shows the same value for
each of them. To keep the starting bar length `sqrt 2` (the value at `(a, b) = (1, 1)`),
`(a, b)` must stay on the ellipse `a^2 - a b + b^2 = 1`. Solving that quadratic for `b`
(`long`) and taking `a = 1 - t` gives a continuous path on `[0, 1]`; the three named
configurations are read off by evaluating at `t = 0`, `icoTime`, `1`.

Comparison with the literature. [KusnerEtAl2018] (Section 5.5) describes Fuller's motion from
the cuboctahedron to the icosahedron with fixed lengths for the bars of the moving frame (no
formulas given there). [WikiCuboctahedron2026] (section "Cyclical cuboctahedron
transformations") adds the octahedron end, where the twelve vertices pair up into the six
octahedron vertices. So the statement is known qualitatively. The sections consulted describe
the motion qualitatively; we did not find the explicit coordinates `(0, +-a, +-b)` with
`a^2 - a b + b^2 = 1` or this bar-length computation in them, and we read no published
parametrization to compare the route against. [KusnerEtAl2018] points to Verheyen for a
detailed analysis; we did not open that work. The file formally identifies the cuboctahedral,
regular icosahedral and octahedral stages; it gives no formal identification of Jessen's
icosahedron, which the Wikipedia article also lists.

References
* [KusnerEtAl2018] Rob Kusner, Woden Kusner, Jeffrey C. Lagarias, Senya Shlosman,
  "Configuration Spaces of Equal Spheres Touching a Given Sphere: The Twelve Spheres Problem",
  in New Trends in Intuitive Geometry, Bolyai Soc. Math. Stud. 27, Springer, 2018,
  arXiv:1611.10297 (Section 5.5, read via the ar5iv HTML rendering).
* [WikiCuboctahedron2026] Wikipedia contributors, "Cuboctahedron", Wikipedia, 2026 (section
  Kinematics, subsection "Cyclical cuboctahedron transformations"; no identifier).
-/

noncomputable section
namespace Connections.Jitterbug
open CrossMath.Rigidity CrossMath.Struts Synergetics

/-- Twelve sites `(0,+-a,+-b)`, `(+-a,+-b,0)`, `(+-b,0,+-a)` in the vertex order of
`CrossMath.Struts.frame` (`frame x` is `config 2 (x + 1)`). -/
def config (a b : Real) : Sites 12 3 :=
  ![![0, a, b], ![0, a, -b], ![0, -a, b], ![0, -a, -b],
    ![a, b, 0], ![a, -b, 0], ![-a, b, 0], ![-a, -b, 0],
    ![b, 0, a], ![b, 0, -a], ![-b, 0, a], ![-b, 0, -a]]

/-- The root `b` of `a^2 - a b + b^2 = 1` given by the plus sign in the quadratic formula
when `3 * a^2 <= 4`. -/
def long (a : Real) : Real := (a + Real.sqrt (4 - 3 * a ^ 2)) / 2

/-- The jitterbug path: cuboctahedron at `t = 0`, octahedron at `t = 1`. -/
def jitter (t : Real) : Sites 12 3 := config (1 - t) (long (1 - t))

/-- The parameter of the regular icosahedron. -/
def icoTime : Real := 1 - Real.sqrt 2 / 2

/-- The 24 non-brace bars of `CrossMath.Struts.bars`, written out as an explicit list of vertex
pairs: the table that lets `config_bar` compute each squared length from `config`. -/
theorem unbraced_eq : unbraced =
    ![(0,4), (1,4), (2,5), (3,5), (0,6), (1,6), (2,7), (3,7), (4,8), (4,9), (5,8), (5,9),
      (6,10), (6,11), (7,10), (7,11), (0,8), (1,9), (2,8), (3,9), (0,10), (1,11), (2,10),
      (3,11)] := by
  funext k; fin_cases k <;> rfl

/-- Every one of the 24 bars of `config a b` has squared length `2 (a^2 - a b + b^2)`. -/
theorem config_bar (a b : Real) (k : Fin 24) :
    lengthSq (config a b) (unbraced k).1 (unbraced k).2 = 2 * (a ^ 2 - a * b + b ^ 2) := by
  -- for each of the 24 bars, expand the squared distance coordinate by coordinate; `ring`
  -- checks that the result equals `2 (a^2 - a b + b^2)` as a polynomial identity
  rw [unbraced_eq]
  fin_cases k <;> simp [lengthSq, config, Fin.sum_univ_three] <;> ring

/-- The defining relation of `long`: if `3 a^2 <= 4` (so `4 - 3 a^2` is nonnegative and
`sqrt (4 - 3 a^2) ^ 2 = 4 - 3 a^2`) then `a^2 - a b + b^2 = 1` for `b = long a`. -/
theorem long_rel {a : Real} (ha : 3 * a ^ 2 <= 4) : a ^ 2 - a * long a + long a ^ 2 = 1 := by
  -- write `s = sqrt (4 - 3 a^2)` and `b = (a + s) / 2`; expanding gives
  -- `a^2 - a b + b^2 = (3 a^2 + s^2) / 4`, and `nlinarith` uses `hs : s^2 = 4 - 3 a^2` to see the
  -- numerator is `4`
  have hs := Real.sq_sqrt (show (0:Real) <= 4 - 3 * a ^ 2 by linarith)
  unfold long
  nlinarith [hs]

/-- On `[0, 1]` the short coordinate is at most the long one. -/
theorem le_long {a : Real} (ha : 0 <= a) (h1 : a <= 1) : a <= long a := by
  -- `a^2 <= 4 - 3 a^2` because `4 a^2 <= 4` for `0 <= a <= 1`; take square roots (monotone),
  -- and `sqrt (a^2) = a` for `a >= 0`; then `a <= (a + sqrt(...)) / 2` is linear
  have h : Real.sqrt (a ^ 2) <= Real.sqrt (4 - 3 * a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_sq ha] at h
  unfold long; linarith

/-- W4: all 24 bar lengths stay equal to `sqrt 2` along the whole path (the squared length is `2`)
for `0 <= t <= 1`. Reason: `config_bar` gives `2 (a^2 - a b + b^2)` and `long_rel` makes the bracket
`1`; the hypothesis `3 (1-t)^2 <= 4` that `long_rel` needs follows from `0 <= 1 - t <= 1`. -/
theorem jitter_bar {t : Real} (h0 : 0 <= t) (h1 : t <= 1) (k : Fin 24) :
    lengthSq (jitter t) (unbraced k).1 (unbraced k).2 = 2 := by
  rw [jitter, config_bar, long_rel (by nlinarith)]; ring

/-- The formula defines a continuous path for all real `t`. Lean's real square root is continuous
on the whole real line and equals zero at negative inputs; the bar-length theorem above is stated
only for `0 <= t <= 1`. -/
theorem jitter_continuous : Continuous jitter := by
  -- each coordinate is zero, `1 - t`, `long (1 - t)`, or the negative of one of the last two;
  -- each of these is continuous
  have hl : Continuous fun t : Real => long (1 - t) := by unfold long; fun_prop
  have ha : Continuous fun t : Real => 1 - t := by fun_prop
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [jitter, config] <;> first | exact continuous_const | fun_prop

/-- `CrossMath.Struts.frame x`, rescaled by `r` about the origin, is a `config`. -/
theorem rescale_frame (x r : Real) : rescale (frame x) r 0 = config (2 * r) ((x + 1) * r) := by
  -- compare the 12 x 3 coordinates one at a time; each is a polynomial identity (`ring`)
  funext i j
  fin_cases i <;> fin_cases j <;> simp [rescale, frame, config] <;> ring

/-- `long 1 = 1`: `(1 + sqrt 1) / 2 = 1`. -/
theorem long_one : long 1 = 1 := by
  unfold long; norm_num

/-- `long 0 = 1`: `(0 + sqrt 4) / 2 = 1`. -/
theorem long_zero : long 0 = 1 := by
  have : Real.sqrt 4 = 2 := by
    rw [show (4:Real) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  unfold long; norm_num [this]

/-- At `a = sqrt 2 / 2` the long coordinate is the golden ratio times `a`: the discriminant
`4 - 3 a^2 = 4 - 3/2 = 5/2` is `(sqrt 2 * sqrt 5 / 2)^2`, so `long a = (a + a sqrt 5) / 2`, which is
`goldenRatio * a`. This is the icosahedron's golden-ratio vertex coordinates. -/
theorem long_ico : long (Real.sqrt 2 / 2) = Real.goldenRatio * (Real.sqrt 2 / 2) := by
  have h2 := Real.sq_sqrt (show (0:Real) <= 2 by norm_num)
  have h5 := Real.sq_sqrt (show (0:Real) <= 5 by norm_num)
  -- rewrite the radicand as a perfect square so that `Real.sqrt_sq` removes the root
  have e : 4 - 3 * (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 * Real.sqrt 5 / 2) ^ 2 := by
    rw [show 4 - 3 * (Real.sqrt 2 / 2) ^ 2 = 4 - 3 * Real.sqrt 2 ^ 2 / 4 by ring,
      show (Real.sqrt 2 * Real.sqrt 5 / 2) ^ 2 = Real.sqrt 2 ^ 2 * Real.sqrt 5 ^ 2 / 4 by ring,
      h2, h5]
    norm_num
  -- after removing the root the goal is `(a + a * sqrt 5) / 2 = ((1 + sqrt 5) / 2) * a`, an identity
  unfold long
  rw [e, Real.sqrt_sq (by positivity), Real.goldenRatio]
  ring

/-- Start of the path: the CrossMath cuboctahedron `vectorEq`, with its labels. Reason: at `t = 0`
we have `a = 1` and `b = long 1 = 1`. By `fcc_match`, `vectorEq` is `frame 1` rescaled by `1/2`
about the origin; in `rescale_frame` this gives `a = 2 * (1/2) = 1` and `b = (1 + 1) * (1/2) = 1`,
with the same labels. -/
theorem jitter_zero : jitter 0 = vectorEq := by
  rw [fcc_match, rescale_frame, jitter, sub_zero, long_one]; norm_num

/-- Icosahedral stage: the CrossMath regular icosahedron `regular`, with its labels. Reason: at
`icoTime` we have `a = sqrt 2 / 2` and `b = goldenRatio * a` (`long_ico`). In `ico_match`, the
rescaled `frame` has coordinate magnitudes `2 * (scale / 2) = scale` and
`((2 * goldenRatio - 1) + 1) * (scale / 2) = goldenRatio * scale`, where `scale = sqrt 2 / 2`;
these are the same `a` and `b`. -/
theorem jitter_ico : jitter icoTime = regular := by
  rw [ico_match, rescale_frame, jitter, icoTime, sub_sub_cancel, long_ico, CrossMath.Icosa.scale]
  congr 1 <;> ring

/-- The six unit vectors `+-e_i`: a regular octahedron with edge `sqrt 2`. -/
def octa : Fin 6 -> Point :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- At `t = 1`: `a = 0` and `b = long 0 = 1`, so the configuration is `config 0 1`. -/
theorem jitter_one : jitter 1 = config 0 1 := by
  rw [jitter, sub_self, long_zero]

/-- End of the path: the twelve sites cover exactly the six octahedron vertices. -/
theorem jitter_one_range : Set.range (jitter 1) = Set.range octa := by
  -- two inclusions. With `a = 0`, each of the twelve sites of `config 0 1` equals one of
  -- `+-e_i`; the explicit witness index is listed for each site. Conversely each of the six
  -- octahedron vertices is the image of some site.
  rw [jitter_one]
  apply Set.Subset.antisymm (Set.range_subset_iff.mpr fun i => ?_)
    (Set.range_subset_iff.mpr fun i => ?_)
  . fin_cases i
    exacts [Exists.intro 4 (by simp [config, octa]), Exists.intro 5 (by simp [config, octa]),
      Exists.intro 4 (by simp [config, octa]), Exists.intro 5 (by simp [config, octa]),
      Exists.intro 2 (by simp [config, octa]), Exists.intro 3 (by simp [config, octa]),
      Exists.intro 2 (by simp [config, octa]), Exists.intro 3 (by simp [config, octa]),
      Exists.intro 0 (by simp [config, octa]), Exists.intro 0 (by simp [config, octa]),
      Exists.intro 1 (by simp [config, octa]), Exists.intro 1 (by simp [config, octa])]
  . fin_cases i
    exacts [Exists.intro 8 (by simp [config, octa]), Exists.intro 10 (by simp [config, octa]),
      Exists.intro 4 (by simp [config, octa]), Exists.intro 5 (by simp [config, octa]),
      Exists.intro 0 (by simp [config, octa]), Exists.intro 1 (by simp [config, octa])]

/-- The CrossMath octahedron `{x | |x 0| + |x 1| + |x 2| <= 1}` is convex. -/
theorem oct_one_convex : Convex Real (CrossMath.Solids.oct 1) := by
  -- write `L(x) = |x 0| + |x 1| + |x 2|`. In each coordinate (triangle inequality),
  -- `|a u + b v| <= a |u| + b |v|` for `a, b >= 0`; summing gives `L(a x + b y) <= a L(x) + b L(y)`
  intro x hx y hy a b ha hb hab
  simp only [CrossMath.Solids.oct, Set.mem_setOf_eq, Fin.sum_univ_three] at hx hy
  simp only [CrossMath.Solids.oct, Set.mem_setOf_eq, Fin.sum_univ_three, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have h : forall u v : Real, abs (a * u + b * v) <= a * abs u + b * abs v := fun u v =>
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  -- `nlinarith` adds the three coordinate bounds and uses `a * L(x) <= a`, `b * L(y) <= b`, so
  -- `L(a x + b y) <= a + b = 1`
  nlinarith [h (x 0) (y 0), h (x 1) (y 1), h (x 2) (y 2), mul_le_mul_of_nonneg_left hx ha,
    mul_le_mul_of_nonneg_left hy hb]

/-- One sixth of the slack in the inequality `|x 0| + |x 1| + |x 2| <= 1`. For a point of `oct 1`
this is the amount added to each of the six vertex weights in `octWeights`. -/
def octSlack (x : Point) : Real := (1 - (abs (x 0) + abs (x 1) + abs (x 2))) / 6

/-- Convex-combination weights of `x` on the six vertices `octa`, for `x` in `oct 1`. With
`s = octSlack x`, the weight on `+e_i` is `(|x_i| + x_i) / 2 + s` and on `-e_i` is
`(|x_i| - x_i) / 2 + s`. They are nonnegative. Each pair contributes `|x_i| + 2 s` to the total
weight and `x_i` to coordinate `i` of the weighted sum, so the six weights add to `1` and
reconstruct `x`. -/
def octWeights (x : Point) : Fin 6 -> Real :=
  ![(abs (x 0) + x 0) / 2 + octSlack x, (abs (x 0) - x 0) / 2 + octSlack x,
    (abs (x 1) + x 1) / 2 + octSlack x, (abs (x 1) - x 1) / 2 + octSlack x,
    (abs (x 2) + x 2) / 2 + octSlack x, (abs (x 2) - x 2) / 2 + octSlack x]

/-- End of the path, as a solid: the convex hull of the twelve sites is the CrossMath
octahedron `CrossMath.Solids.oct 1`. -/
theorem jitter_one_hull : convexHull Real (Set.range (jitter 1)) = CrossMath.Solids.oct 1 := by
  -- hull <= oct 1: the six vertices lie in the convex set `oct 1`, and the hull is the smallest
  -- convex set containing them. oct 1 <= hull: write each `x` in `oct 1` as the convex
  -- combination with weights `octWeights x` of the six vertices, hence it lies in the hull.
  rw [jitter_one_range]
  apply Set.Subset.antisymm
  . refine convexHull_min (Set.range_subset_iff.mpr fun i => ?_) oct_one_convex
    fin_cases i <;> simp [CrossMath.Solids.oct, octa, Fin.sum_univ_three]
  . intro x hx
    simp only [CrossMath.Solids.oct, Set.mem_setOf_eq, Fin.sum_univ_three] at hx
    have hs : 0 <= octSlack x := by unfold octSlack; linarith
    -- the three facts needed: weights `>= 0` (from `|x_i| >= +-x_i` and nonnegative slack, by
    -- `linarith`), weights sum to `1` (`ring`), vertices are in the hull
    have hm := (convex_convexHull Real (Set.range octa)).sum_mem (t := Finset.univ)
      (w := octWeights x) (z := octa)
      (fun i _ => by
        fin_cases i <;> simp [octWeights] <;>
          linarith [le_abs_self (x 0), neg_abs_le (x 0), le_abs_self (x 1), neg_abs_le (x 1),
            le_abs_self (x 2), neg_abs_le (x 2)])
      (by simp [Fin.sum_univ_six, octWeights, octSlack]; ring)
      (fun i _ => subset_convexHull Real _ (Set.mem_range_self i))
    convert hm
    funext k
    fin_cases k <;> simp [Finset.sum_apply, Fin.sum_univ_six, octa, octWeights] <;> ring

/-- At the end of the path each of the six CrossMath braces has collapsed to a point: the two
endpoints of each brace agree in the other two coordinates, and the coordinate that changes from
`a` to `-a` is zero at this endpoint. -/
theorem jitter_one_braces (k : Fin 6) :
    jitter 1 (bars (Fin.natAdd 24 k)).1 = jitter 1 (bars (Fin.natAdd 24 k)).2 := by
  have hb : bars (Fin.natAdd 24 k) = ![(0,2), (1,3), (4,6), (5,7), (8,9), (10,11)] k := by
    fin_cases k <;> rfl
  rw [hb, jitter_one]
  fin_cases k <;> funext m <;> fin_cases m <;> simp [config]

end Connections.Jitterbug
