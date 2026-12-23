import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact crease reflection and the two-point fold

The sheet is a real coordinate plane with its ordinary Euclidean distance.
A crease reflection acts on the whole plane. A physical flat fold moves
only one closed half-plane. For the Huzita–Hatori two-point condition we
ask where the reflected marks lie, in the ideal unlimited sheet model.

The two marks in `aligns` encode the coefficients. Their first target
fixes the intercept for each slope. The second target then gives a
cubic in the slope. No vertical line can move the first mark up to
height one, so `o6_all_creases` loses no solutions.

Compare [Niijima2023], Theorem 1.2 on p. 2 and the proof on pp. 4-5.
Change coordinates to X = 2y - 1 and Y = c - a - 2x and use the paper's
coefficients (-a,-b,c). The two targets become X = 1 and Y = -a - c.
For slope s the crease becomes X + s Y = s squared. This also describes
s = 0 without choosing a single intercept on the vertical axis.

The test reflects both marks across the entire line. It doesn't require
the marks to lie on the same moving panel. In `cube_doubling` the
positive cube root is the slope of a suitable line. No finite sheet,
motion or measurement of a segment enters the existence statement.

References
[Niijima2023] Manami Niijima.
On Beloch's curve that appears when solving real cubics with origami.
Preprint, version 1, 2023. arxiv:2312.10780
-/

set_option autoImplicit false
namespace Synergetics.Origami
noncomputable section

/-- Plane coordinates stored as an ordered pair of real numbers. -/
abbrev XY := ℝ × ℝ

/-- Squared Euclidean distance. -/
def sq (p q : XY) := (p.1-q.1)^2 + (p.2-q.2)^2

/-- Read the pair as a two-dimensional Euclidean vector for the ordinary distance function. -/
def euclid (p : XY) : EuclideanSpace ℝ (Fin 2) := !₂[p.1,p.2]

/-- In two coordinates the Euclidean distance is the square root of the sum of squared differences. -/
theorem euclidean_distance (p q : XY) :
    dist (euclid p) (euclid q) = Real.sqrt (sq p q) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, euclid, sq, sq_abs]

/-- Equation a x + b y + c = 0 with nonzero normal. -/
structure Crease where
  a : ℝ
  b : ℝ
  c : ℝ
  valid : 0 < a^2+b^2

namespace Crease

/-- Evaluate the crease equation. Its sign records which half-plane contains the point. -/
def level (l : Crease) (p : XY) := l.a*p.1 + l.b*p.2 + l.c
/-- Subtract twice the signed normal displacement to reflect a point across the line. -/
def mirror (l : Crease) (p : XY) : XY :=
  let k := 2*l.level p/(l.a^2+l.b^2)
  (p.1 - k*l.a, p.2 - k*l.b)

/-- Keep the nonpositive half-plane fixed and reflect the other half into it. -/
def fold (l : Crease) (p : XY) : XY := if l.level p ≤ 0 then p else l.mirror p

/-- Reflection reverses the sign of the line equation while preserving its magnitude. -/
theorem reverse_level (l : Crease) (p : XY) : l.level (l.mirror p) = -l.level p := by
  have h := l.valid.ne'
  -- The squared normal length in the displacement cancels because the crease has a nonzero normal.
  simp only [level,mirror]
  field_simp <;> ring

/-- A point is fixed exactly on the crease, where the normal displacement vanishes. -/
theorem fixed_iff (l : Crease) (p : XY) : l.mirror p = p ↔ l.level p = 0 := by
  constructor
  · intro h
    -- A fixed level must equal its negative, so it is zero.
    have e := l.reverse_level p
    rw [h] at e
    linarith
  · intro h
    -- At level zero the reflection subtracts the zero vector.
    simp [mirror,h]

/-- Reflecting twice restores the point because the second displacement is the negative of the first. -/
theorem involution (l : Crease) (p : XY) : l.mirror (l.mirror p) = p := by
  unfold mirror
  change (p.1-2*l.level p/(l.a^2+l.b^2)*l.a-2*l.level (l.mirror p)/(l.a^2+l.b^2)*l.a,
    p.2-2*l.level p/(l.a^2+l.b^2)*l.b-2*l.level (l.mirror p)/(l.a^2+l.b^2)*l.b) = _
  -- The first reflection reverses the level. The two multiples of the same normal then cancel.
  rw [reverse_level]
  ext <;> ring

/-- Exact distance change when just one point is reflected. -/
theorem mirror_change (l : Crease) (p q : XY) :
    sq (l.mirror p) q = sq p q + 4*l.level p*l.level q/(l.a^2+l.b^2) := by
  have h := l.valid.ne'
  -- Expand the two squares. The normal length is positive, so the correction can share one
  -- denominator.
  simp only [sq,mirror,level]
  field_simp <;> ring

/-- Reflecting both points leaves squared distance unchanged because the two corrections cancel. -/
theorem mirror_sq (l : Crease) (p q : XY) : sq (l.mirror p) (l.mirror q) = sq p q := by
  have flip (x y : XY) : sq x y = sq y x := by unfold sq; ring
  rw [mirror_change, reverse_level, flip p (l.mirror q), mirror_change, flip q p]
  ring

/-- Taking square roots transfers squared-distance preservation to the Euclidean metric. -/
theorem mirror_isometry (l : Crease) (p q : XY) :
    dist (euclid (l.mirror p)) (euclid (l.mirror q)) = dist (euclid p) (euclid q) := by
  rw [euclidean_distance, euclidean_distance, mirror_sq]

/-- Every folded point ends up on the crease or on its nonpositive side. -/
theorem fold_side (l : Crease) (p : XY) : l.level (l.fold p) ≤ 0 := by
  unfold fold
  -- The fixed side already qualifies. The other side changes sign under reflection.
  split
  · assumption
  · rw [reverse_level]; linarith

/-- A second fold along the same oriented crease fixes every point of the folded image. -/
theorem fold_idempotent (l : Crease) (p : XY) : l.fold (l.fold p) = l.fold p :=
  if_pos (l.fold_side p)

/-- Distances are unchanged on each panel, and can only shrink across a crease. -/
theorem fold_nonexpanding (l : Crease) (p q : XY) :
    sq (l.fold p) (l.fold q) ≤ sq p q := by
  -- When just one point moves the two original levels have opposite weak signs, so the correction is
  -- nonpositive.
  have cross (x y : XY) (hx : ¬ l.level x ≤ 0) (hy : l.level y ≤ 0) :
      sq (l.mirror x) y ≤ sq x y := by
    rw [mirror_change]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (le_of_not_ge hx)) hy) l.valid.le)
  have flip (x y : XY) : sq x y = sq y x := by unfold sq; ring
  unfold fold
  -- The four side choices reduce to neither point moving, one point moving, or a common reflection.
  split <;> split
  · exact le_rfl
  · rw [flip p (l.mirror q), flip p q]
    apply cross <;> assumption
  · apply cross <;> assumption
  · exact (mirror_sq ..).le

end Crease

/-- The crease y = s x + t. -/
def graphLine (s t : ℝ) : Crease := ⟨s,-1,t,by nlinarith [sq_nonneg s]⟩

/-- Slope and intercept describe every crease except a vertical one. -/
theorem graph_normalization (l : Crease) (hb : l.b ≠ 0) (p : XY) :
    (graphLine (-l.a/l.b) (-l.c/l.b)).mirror p = l.mirror p := by
  -- Both equations have nonzero normals. Rescaling cancels from the normal displacement in each
  -- coordinate.
  have h := l.valid.ne'
  have k := (graphLine (-l.a/l.b) (-l.c/l.b)).valid.ne'
  simp only [Crease.mirror,Crease.level,graphLine,Prod.mk.injEq] at k ⊢
  constructor <;> field_simp <;> ring

/-- The first mark must land on y = 1 and the second on x = c.
The marks encode a monic cubic with coefficients a,b,c. -/
def aligns (a b c : ℝ) (l : Crease) : Prop :=
  (l.mirror ((c-a)/2,0)).2 = 1 ∧ (l.mirror (0,(1-b)/2)).1 = c

/-- A vertical mirror leaves the first mark at height zero, contradicting the first alignment. -/
theorem aligns_nonvertical {a b c : ℝ} {l : Crease} (h : aligns a b c l) : l.b ≠ 0 := by
  intro hv
  have e := h.1
  simp [Crease.mirror,hv] at e

/-- Both the intercept and the cubic condition are necessary and sufficient.
The slope may be zero. -/
theorem o6_iff (a b c s t : ℝ) :
    aligns a b c (graphLine s t) ↔
      t = (1+s^2-s*(c-a))/2 ∧ s^3+a*s^2+b*s+c = 0 := by
  -- The squared normal length is one plus the squared slope and cannot vanish.
  have h : s^2+(-1:ℝ)^2 ≠ 0 := by nlinarith [sq_nonneg s]
  simp only [aligns,graphLine,Crease.mirror,Crease.level]
  constructor
  · rintro ⟨u,v⟩
    -- Solve the first reflection condition for the intercept. Eliminate it from the second without
    -- dividing by slope.
    field_simp at u v
    constructor
    · linarith
    · linear_combination -s * u - v
  · rintro ⟨rfl,e⟩
    -- Substituting the intercept verifies the first condition. The remaining error vanishes by the
    -- cubic.
    constructor
    · field_simp <;> ring
    · field_simp; linear_combination -e

/-- Normalizing a nonvertical line gives a necessary and sufficient test for every crease
representation. -/
theorem o6_all_creases (a b c : ℝ) (l : Crease) :
    aligns a b c l ↔ l.b ≠ 0 ∧
      -l.c/l.b = (1+(-l.a/l.b)^2-(-l.a/l.b)*(c-a))/2 ∧
      (-l.a/l.b)^3 + a*(-l.a/l.b)^2 + b*(-l.a/l.b) + c = 0 := by
  -- A vertical line fails both tests. Otherwise the normalized line has the same reflection on both
  -- marks.
  by_cases hb : l.b = 0
  · exact iff_of_false (fun e => aligns_nonvertical e hb) (fun e => e.1 hb)
  rw [and_iff_right hb,← o6_iff]
  simp only [aligns, graph_normalization l hb]

/-- There exists a crease satisfying both alignments whose positive slope has cube two.
Here the slope encodes the required value. -/
theorem cube_doubling :
    ∃ s t : ℝ, 0 < s ∧ aligns 0 0 (-2) (graphLine s t) ∧ s^3 = 2 := by
  -- Start with the positive real cube root. Its cube is two by the real power law.
  let s := (2 : ℝ)^((↑(3:Nat) : ℝ)⁻¹)
  have e : s^3 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  -- Use the forced intercept and substitute the cubic with constant term minus two.
  refine ⟨s,(1+s^2-s*(-2-0))/2,Real.rpow_pos_of_pos (by norm_num) _,?_,e⟩
  rw [o6_iff]
  exact ⟨rfl,by linarith⟩

end
end Synergetics.Origami
