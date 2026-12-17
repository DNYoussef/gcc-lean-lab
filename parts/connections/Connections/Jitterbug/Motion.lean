import CrossMath.Endpoints

/-!
# The jitterbug: a finite motion of the cuboctahedral bar frame (plan item 2.6, W4)

Source: the project's private notes (not published). They ask whether the first-order
internal modes of the cuboctahedral bar frame extend to a finite motion that keeps every bar
length fixed, and they ask for Fuller's jitterbug path together with 66 non-overlap
inequalities along it.

CrossMath already proves that the 24-bar cuboctahedron `CrossMath.Struts.vectorEq` with bars
`CrossMath.Struts.unbraced` has exactly six internal first-order modes (`ve_internal`). Here we
give one explicit finite motion of that same labelled frame, with all 24 bar lengths constant.

The vertices keep the cyclic shape of `CrossMath.Struts.frame`:
`(0, +-a, +-b)`, `(+-a, +-b, 0)`, `(+-b, 0, +-a)`, in the same vertex order. The 24 bars are the
edges of the 8 triangles (one per sign octant), and every bar has squared length
`2 (a^2 - a b + b^2)`. Fuller's jitterbug keeps `a^2 - a b + b^2 = 1`:
`a = 1 - t` and `b = long a` for `t` in `[0, 1]`.

* `t = 0`: `a = b = 1`, exactly `CrossMath.Struts.vectorEq` (`jitter_zero`).
* `t = icoTime = 1 - sqrt 2 / 2`: exactly `CrossMath.Struts.regular`, the regular icosahedron
  (`jitter_ico`).
* `t = 1`: `a = 0, b = 1`; the six brace pairs of `CrossMath.Struts.bars` coincide and the
  twelve sites cover the six vertices `+-e_i` of a regular octahedron (`jitter_one_range`),
  whose convex hull is the CrossMath octahedron `CrossMath.Solids.oct 1` (`jitter_one_hull`).

Proved: continuity of the motion, constancy of all 24 bar lengths on `[0, 1]`, and the three
endpoint identifications. Each triangle keeps its three side lengths, so it moves rigidly;
the rotation angle of each triangle is not computed here. Not proved: that this motion is
tangent to any particular one of the six first-order modes, or anything about the other five.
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

theorem unbraced_eq : unbraced =
    ![(0,4), (1,4), (2,5), (3,5), (0,6), (1,6), (2,7), (3,7), (4,8), (4,9), (5,8), (5,9),
      (6,10), (6,11), (7,10), (7,11), (0,8), (1,9), (2,8), (3,9), (0,10), (1,11), (2,10),
      (3,11)] := by
  funext k; fin_cases k <;> rfl

/-- Every one of the 24 bars of `config a b` has squared length `2 (a^2 - a b + b^2)`. -/
theorem config_bar (a b : Real) (k : Fin 24) :
    lengthSq (config a b) (unbraced k).1 (unbraced k).2 = 2 * (a ^ 2 - a * b + b ^ 2) := by
  rw [unbraced_eq]
  fin_cases k <;> simp [lengthSq, config, Fin.sum_univ_three] <;> ring

theorem long_rel {a : Real} (ha : 3 * a ^ 2 <= 4) : a ^ 2 - a * long a + long a ^ 2 = 1 := by
  have hs := Real.sq_sqrt (show (0:Real) <= 4 - 3 * a ^ 2 by linarith)
  unfold long
  nlinarith [hs]

/-- On `[0, 1]` the short coordinate is at most the long one. -/
theorem le_long {a : Real} (ha : 0 <= a) (h1 : a <= 1) : a <= long a := by
  have h : Real.sqrt (a ^ 2) <= Real.sqrt (4 - 3 * a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_sq ha] at h
  unfold long; linarith

/-- W4: all 24 bar lengths stay equal to `sqrt 2` along the whole path. -/
theorem jitter_bar {t : Real} (h0 : 0 <= t) (h1 : t <= 1) (k : Fin 24) :
    lengthSq (jitter t) (unbraced k).1 (unbraced k).2 = 2 := by
  rw [jitter, config_bar, long_rel (by nlinarith)]; ring

theorem jitter_continuous : Continuous jitter := by
  have hl : Continuous fun t : Real => long (1 - t) := by unfold long; fun_prop
  have ha : Continuous fun t : Real => 1 - t := by fun_prop
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [jitter, config] <;> first | exact continuous_const | fun_prop

/-- `CrossMath.Struts.frame x`, rescaled by `r` about the origin, is a `config`. -/
theorem rescale_frame (x r : Real) : rescale (frame x) r 0 = config (2 * r) ((x + 1) * r) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [rescale, frame, config] <;> ring

theorem long_one : long 1 = 1 := by
  unfold long; norm_num

theorem long_zero : long 0 = 1 := by
  have : Real.sqrt 4 = 2 := by
    rw [show (4:Real) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  unfold long; norm_num [this]

theorem long_ico : long (Real.sqrt 2 / 2) = Real.goldenRatio * (Real.sqrt 2 / 2) := by
  have h2 := Real.sq_sqrt (show (0:Real) <= 2 by norm_num)
  have h5 := Real.sq_sqrt (show (0:Real) <= 5 by norm_num)
  have e : 4 - 3 * (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 * Real.sqrt 5 / 2) ^ 2 := by
    rw [show 4 - 3 * (Real.sqrt 2 / 2) ^ 2 = 4 - 3 * Real.sqrt 2 ^ 2 / 4 by ring,
      show (Real.sqrt 2 * Real.sqrt 5 / 2) ^ 2 = Real.sqrt 2 ^ 2 * Real.sqrt 5 ^ 2 / 4 by ring,
      h2, h5]
    norm_num
  unfold long
  rw [e, Real.sqrt_sq (by positivity), Real.goldenRatio]
  ring

/-- Start of the path: the CrossMath cuboctahedron `vectorEq`, with its labels. -/
theorem jitter_zero : jitter 0 = vectorEq := by
  rw [fcc_match, rescale_frame, jitter, sub_zero, long_one]; norm_num

/-- Middle of the path: the CrossMath regular icosahedron `regular`, with its labels. -/
theorem jitter_ico : jitter icoTime = regular := by
  rw [ico_match, rescale_frame, jitter, icoTime, sub_sub_cancel, long_ico, CrossMath.Icosa.scale]
  congr 1 <;> ring

/-- The six unit vectors `+-e_i`: a regular octahedron with edge `sqrt 2`. -/
def octa : Fin 6 -> Point :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

theorem jitter_one : jitter 1 = config 0 1 := by
  rw [jitter, sub_self, long_zero]

/-- End of the path: the twelve sites cover exactly the six octahedron vertices. -/
theorem jitter_one_range : Set.range (jitter 1) = Set.range octa := by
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
  intro x hx y hy a b ha hb hab
  simp only [CrossMath.Solids.oct, Set.mem_setOf_eq, Fin.sum_univ_three] at hx hy
  simp only [CrossMath.Solids.oct, Set.mem_setOf_eq, Fin.sum_univ_three, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have h : forall u v : Real, abs (a * u + b * v) <= a * abs u + b * abs v := fun u v =>
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  nlinarith [h (x 0) (y 0), h (x 1) (y 1), h (x 2) (y 2), mul_le_mul_of_nonneg_left hx ha,
    mul_le_mul_of_nonneg_left hy hb]

/-- One sixth of the slack `1 - (|x 0| + |x 1| + |x 2|)`. -/
def octSlack (x : Point) : Real := (1 - (abs (x 0) + abs (x 1) + abs (x 2))) / 6

/-- Barycentric weights of `x` on the six vertices `octa`. -/
def octWeights (x : Point) : Fin 6 -> Real :=
  ![(abs (x 0) + x 0) / 2 + octSlack x, (abs (x 0) - x 0) / 2 + octSlack x,
    (abs (x 1) + x 1) / 2 + octSlack x, (abs (x 1) - x 1) / 2 + octSlack x,
    (abs (x 2) + x 2) / 2 + octSlack x, (abs (x 2) - x 2) / 2 + octSlack x]

/-- End of the path, as a solid: the convex hull of the twelve sites is the CrossMath
octahedron `CrossMath.Solids.oct 1`. -/
theorem jitter_one_hull : convexHull Real (Set.range (jitter 1)) = CrossMath.Solids.oct 1 := by
  rw [jitter_one_range]
  apply Set.Subset.antisymm
  . refine convexHull_min (Set.range_subset_iff.mpr fun i => ?_) oct_one_convex
    fin_cases i <;> simp [CrossMath.Solids.oct, octa, Fin.sum_univ_three]
  . intro x hx
    simp only [CrossMath.Solids.oct, Set.mem_setOf_eq, Fin.sum_univ_three] at hx
    have hs : 0 <= octSlack x := by unfold octSlack; linarith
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

/-- At the end of the path each of the six CrossMath braces has collapsed to a point. -/
theorem jitter_one_braces (k : Fin 6) :
    jitter 1 (bars (Fin.natAdd 24 k)).1 = jitter 1 (bars (Fin.natAdd 24 k)).2 := by
  have hb : bars (Fin.natAdd 24 k) = ![(0,2), (1,3), (4,6), (5,7), (8,9), (10,11)] k := by
    fin_cases k <;> rfl
  rw [hb, jitter_one]
  fin_cases k <;> funext m <;> fin_cases m <;> simp [config]

end Connections.Jitterbug
