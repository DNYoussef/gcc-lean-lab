import CrossMath.Endpoints

/-!
# The jitterbug: a finite motion of the cuboctahedral bar frame (plan item 2.6, W4)

Source: `Downloads/math/CrossMath-Guide.md:268` ("The next unresolved mechanical question is
whether the internal infinitesimal modes integrate to finite motions with specified bar
lengths ... The twelve-vertex calculation here is first order") and
`Synergetics_Research_Review.md:22` ("Formalize the normalized jitterbug path with all 66
nonoverlap inequalities").

CrossMath already proves that the 24-bar cuboctahedron `CrossMath.Struts.vectorEq` with bars
`CrossMath.Struts.unbraced` has exactly six internal first-order modes (`ve_internal`). Here we
give one explicit finite motion of that same labelled frame, with all 24 bar lengths constant.

The vertices keep the cyclic shape of `CrossMath.Struts.frame`:
`(0, +-a, +-b)`, `(+-a, +-b, 0)`, `(+-b, 0, +-a)`, in the same vertex order. The 24 bars are the
edges of the 8 triangles (one per sign octant), and every bar has squared length
`2 (a^2 - a b + b^2)`. Fuller's jitterbug keeps `a^2 - a b + b^2 = 1`:
`a = 1 - t` and `b = long a`, the larger root, for `t` in `[0, 1]`.

* `t = 0`: `a = b = 1`, exactly `CrossMath.Struts.vectorEq` (`jitter_zero`).
* `t = icoTime = 1 - sqrt 2 / 2`: exactly `CrossMath.Struts.regular`, the regular icosahedron
  (`jitter_ico`).
* `t = 1`: `a = 0, b = 1`; the six brace pairs of `CrossMath.Struts.bars` coincide and the
  twelve sites cover the six vertices `+-e_i` of a regular octahedron (`jitter_one_range`).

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

/-- The larger root `b` of `a^2 - a b + b^2 = 1`. -/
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

/-- At the end of the path each of the six CrossMath braces has collapsed to a point. -/
theorem jitter_one_braces (k : Fin 6) :
    jitter 1 (bars (Fin.natAdd 24 k)).1 = jitter 1 (bars (Fin.natAdd 24 k)).2 := by
  have hb : bars (Fin.natAdd 24 k) = ![(0,2), (1,3), (4,6), (5,7), (8,9), (10,11)] k := by
    fin_cases k <;> rfl
  rw [hb, jitter_one]
  fin_cases k <;> funext m <;> fin_cases m <;> simp [config]

end Connections.Jitterbug
