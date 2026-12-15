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
-/

set_option autoImplicit false
namespace Synergetics.Origami
noncomputable section

abbrev XY := ℝ × ℝ

/-- Squared Euclidean distance. -/
def sq (p q : XY) := (p.1-q.1)^2 + (p.2-q.2)^2

def euclid (p : XY) : EuclideanSpace ℝ (Fin 2) := !₂[p.1,p.2]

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

def level (l : Crease) (p : XY) := l.a*p.1 + l.b*p.2 + l.c
def mirror (l : Crease) (p : XY) : XY :=
  let k := 2*l.level p/(l.a^2+l.b^2)
  (p.1 - k*l.a, p.2 - k*l.b)

def fold (l : Crease) (p : XY) : XY := if l.level p ≤ 0 then p else l.mirror p

theorem reverse_level (l : Crease) (p : XY) : l.level (l.mirror p) = -l.level p := by
  have h := l.valid.ne'
  simp only [level,mirror]
  field_simp <;> ring

theorem fixed_iff (l : Crease) (p : XY) : l.mirror p = p ↔ l.level p = 0 := by
  constructor
  · intro h
    have e := l.reverse_level p
    rw [h] at e
    linarith
  · intro h
    simp [mirror,h]

theorem involution (l : Crease) (p : XY) : l.mirror (l.mirror p) = p := by
  unfold mirror
  change (p.1-2*l.level p/(l.a^2+l.b^2)*l.a-2*l.level (l.mirror p)/(l.a^2+l.b^2)*l.a,
    p.2-2*l.level p/(l.a^2+l.b^2)*l.b-2*l.level (l.mirror p)/(l.a^2+l.b^2)*l.b) = _
  rw [reverse_level]
  ext <;> ring

/-- Exact distance change when just one point is reflected. -/
theorem mirror_change (l : Crease) (p q : XY) :
    sq (l.mirror p) q = sq p q + 4*l.level p*l.level q/(l.a^2+l.b^2) := by
  have h := l.valid.ne'
  simp only [sq,mirror,level]
  field_simp <;> ring

theorem mirror_sq (l : Crease) (p q : XY) : sq (l.mirror p) (l.mirror q) = sq p q := by
  have flip (x y : XY) : sq x y = sq y x := by unfold sq; ring
  rw [mirror_change, reverse_level, flip p (l.mirror q), mirror_change, flip q p]
  ring

theorem mirror_isometry (l : Crease) (p q : XY) :
    dist (euclid (l.mirror p)) (euclid (l.mirror q)) = dist (euclid p) (euclid q) := by
  rw [euclidean_distance, euclidean_distance, mirror_sq]

theorem fold_side (l : Crease) (p : XY) : l.level (l.fold p) ≤ 0 := by
  unfold fold
  split
  · assumption
  · rw [reverse_level]; linarith

theorem fold_idempotent (l : Crease) (p : XY) : l.fold (l.fold p) = l.fold p :=
  if_pos (l.fold_side p)

/-- Distances are unchanged on each panel, and can only shrink across a crease. -/
theorem fold_nonexpanding (l : Crease) (p q : XY) :
    sq (l.fold p) (l.fold q) ≤ sq p q := by
  have cross (x y : XY) (hx : ¬ l.level x ≤ 0) (hy : l.level y ≤ 0) :
      sq (l.mirror x) y ≤ sq x y := by
    rw [mirror_change]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (le_of_not_ge hx)) hy) l.valid.le)
  have flip (x y : XY) : sq x y = sq y x := by unfold sq; ring
  unfold fold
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
  have h := l.valid.ne'
  have k := (graphLine (-l.a/l.b) (-l.c/l.b)).valid.ne'
  simp only [Crease.mirror,Crease.level,graphLine,Prod.mk.injEq] at k ⊢
  constructor <;> field_simp <;> ring

/-- The first mark must land on y = 1 and the second on x = c.
The marks encode a monic cubic with coefficients a,b,c. -/
def aligns (a b c : ℝ) (l : Crease) : Prop :=
  (l.mirror ((c-a)/2,0)).2 = 1 ∧ (l.mirror (0,(1-b)/2)).1 = c

theorem aligns_nonvertical {a b c : ℝ} {l : Crease} (h : aligns a b c l) : l.b ≠ 0 := by
  intro hv
  have e := h.1
  simp [Crease.mirror,hv] at e

/-- Both the intercept and the cubic condition are necessary and sufficient.
The slope may be zero. -/
theorem o6_iff (a b c s t : ℝ) :
    aligns a b c (graphLine s t) ↔
      t = (1+s^2-s*(c-a))/2 ∧ s^3+a*s^2+b*s+c = 0 := by
  have h : s^2+(-1:ℝ)^2 ≠ 0 := by nlinarith [sq_nonneg s]
  simp only [aligns,graphLine,Crease.mirror,Crease.level]
  constructor
  · rintro ⟨u,v⟩
    field_simp at u v
    constructor
    · linarith
    · linear_combination -s * u - v
  · rintro ⟨rfl,e⟩
    constructor
    · field_simp <;> ring
    · field_simp; linear_combination -e

theorem o6_all_creases (a b c : ℝ) (l : Crease) :
    aligns a b c l ↔ l.b ≠ 0 ∧
      -l.c/l.b = (1+(-l.a/l.b)^2-(-l.a/l.b)*(c-a))/2 ∧
      (-l.a/l.b)^3 + a*(-l.a/l.b)^2 + b*(-l.a/l.b) + c = 0 := by
  by_cases hb : l.b = 0
  · exact iff_of_false (fun e => aligns_nonvertical e hb) (fun e => e.1 hb)
  rw [and_iff_right hb,← o6_iff]
  simp only [aligns, graph_normalization l hb]

/-- A crease for doubling a cube, with the constructed length equal to
the positive slope. -/
theorem cube_doubling :
    ∃ s t : ℝ, 0 < s ∧ aligns 0 0 (-2) (graphLine s t) ∧ s^3 = 2 := by
  let s := (2 : ℝ)^((↑(3:Nat) : ℝ)⁻¹)
  have e : s^3 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  refine ⟨s,(1+s^2-s*(-2-0))/2,Real.rpow_pos_of_pos (by norm_num) _,?_,e⟩
  rw [o6_iff]
  exact ⟨rfl,by linarith⟩

end
end Synergetics.Origami
