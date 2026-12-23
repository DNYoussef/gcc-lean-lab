import Synergetics.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! Two scoped readings of Synergetics 224.40 and 723.06. -/
set_option autoImplicit false
namespace Fuller.Half
open Finset

/-- E counts all edges, B counts those incident to only one face.
S is the sum of planar polygon angles, in degrees. -/
theorem open_angles {I : Type} (faces : Finset I) (sides : I -> Nat)
    {E B : Nat} (valid : forall i, Membership.mem faces i -> 3 <= sides i)
    (inc : faces.sum sides + B = 2*E) :
    faces.sum (fun i => 180*(sides i-2)) + 360*faces.card + 180*B = 360*E := by
  have h : faces.sum (fun i => 180*(sides i-2)) + 360*faces.card =
      180 * faces.sum sides := by
    rw [mul_sum, mul_comm 360, <- Nat.nsmul_eq_mul, <- sum_const, <- sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := valid i hi
    omega
  omega

/-- For a disk whose rim is a simple cycle, each rim vertex is
charged half a turn. B is then both the edge and vertex count there. -/
theorem disk_iff {S V F B E : Nat} (h : S + 360*F + 180*B = 360*E) :
    S + 360 + 180*B = 360*V <-> V + F = E + 1 := by omega

theorem raw_iff {S V F B E : Nat} (h : S + 360*F + 180*B = 360*E)
    (euler : V + F = E + 1) : S + 360 = 360*V <-> B = 0 := by omega

/-- Glue two copies along the rim. The old closed-system formula
then agrees with the open formula, counting each rim vertex once. -/
theorem double_iff {S V F B E : Nat} (h : S + 360*F + 180*B = 360*E) :
    2*S + 720 = 360*(2*V-B) <-> V + F = E + 1 := by
  have a : 2*S + 360*(2*F) = 360*(2*E-B) := by omega
  rw [Synergetics.deficit_iff_euler a]
  omega

/-- Three faces of a tetrahedron and four faces of an octahedron. -/
theorem caps :
    540 + 360 + 180*3 = 360*4 /\ 540 + 360 != 360*4 /\
    720 + 360 + 180*4 = 360*5 /\ 720 + 360 != 360*5 := by decide

end Fuller.Half

namespace Fuller.Load
noncomputable section

/-- A constant-section member supports a fixed load P plus its own
load w times mass. C is the allowed load per mass before applying
the requested safety factor s. All quantities use consistent units. -/
def safe (P w C s m : Real) := s * (P + w*m) <= C*m

def least (P w C s : Real) := s*P / (C-s*w)

theorem threshold {P w C s m : Real} (margin : s*w < C) :
    safe P w C s m <-> least P w C s <= m := by
  unfold safe least
  have d := sub_pos.mpr margin
  constructor
  . intro h
    apply le_of_mul_le_mul_right _ d
    rw [show s*P / (C-s*w) * (C-s*w) = s*P by field_simp]
    linarith
  . intro h
    have k := mul_le_mul_of_nonneg_right h d.le
    rw [show s*P / (C-s*w) * (C-s*w) = s*P by field_simp] at k
    linarith

theorem impossible {P w C s m : Real} (p : 0 < P) (q : 0 < s)
    (hm : 0 <= m) (h : C <= s*w) : Not (safe P w C s m) := by
  unfold safe
  intro bad
  linarith only [bad, mul_pos q p, mul_le_mul_of_nonneg_right h hm]

/-- The total mass multiplier reaches eight at a single load ratio. -/
theorem eight_iff {P w C s : Real} (p : 0 < P) (q : 0 < s)
    (lo : s*w < C) (hi : 2*s*w < C) :
    least P w C (2*s) = 8 * least P w C s <-> 7*s*w = 3*C := by
  have a := sub_pos.mpr lo
  have b := sub_pos.mpr hi
  unfold least
  field_simp
  constructor <;> intro h <;> linarith

/-- Excess above the factor-one baseline is a different quantity. -/
def extra (P w C s : Real) := least P w C s - least P w C 1

/-- Doubling from two to four multiplies excess by eight only for a
particular self-load. Positivity also excludes a zero baseline load. -/
theorem excess_eight_iff {P w C : Real} (p : 0 < P) (hw : 0 <= w)
    (hi : 4*w < C) :
    extra P w C 4 = 8 * extra P w C 2 <-> 26*w = 5*C := by
  have c : 0 < C := by linarith
  have a : 0 < C-w := by linarith
  have b : 0 < C-2*w := by linarith
  have d : 0 < C-4*w := by linarith
  have eq (s : Real) (hs : 0 < C-s*w) :
      extra P w C s = (s-1)*P*C / ((C-s*w)*(C-w)) := by
    unfold extra least
    simp only [one_mul]
    field_simp
    ring
  rw [eq 4 d, eq 2 b]
  have hb : 0 < C-w*2 := by linarith
  field_simp
  constructor <;> intro h <;> linarith

theorem examples :
    least 1 0 1 4 = 2 * least 1 0 1 2 /\
    extra 1 0 1 4 = 3 * extra 1 0 1 2 /\
    extra 1 5 26 4 = 8 * extra 1 5 26 2 /\
    least 1 5 26 4 = 16/3 * least 1 5 26 2 := by
  norm_num [extra,least]

end
end Fuller.Load
