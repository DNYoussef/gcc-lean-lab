import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

namespace FiniteSign
noncomputable section
open Set
variable {t : Real}

def A (t : Real) := 1 + t
def B (t : Real) := 1 + 5/8*t
def C (t : Real) := 1 + 3/4*t
def J (t : Real) := 1/4 * Real.log (A t) + 4/5 * Real.log (B t) - Real.log (C t)
def rate (t : Real) := 3*t^2 / (128*A t*B t*C t)
def F (t : Real) := (A t) ^ (5/4 : Real) - (1 + 5/4*t*(B t) ^ (1/5 : Real))
def lhs (t : Real) := (A t) ^ (1/4 : Real) * (B t) ^ (4/5 : Real)
def slope (t : Real) := (5/4) * (lhs t - C t) / (B t) ^ (4/5 : Real)

theorem positive (h : -1 < t) : 0 < A t /\ 0 < B t /\ 0 < C t := by
  unfold A B C
  constructor
  { linarith }
  constructor <;> linarith

theorem affine (d t : Real) : HasDerivAt (fun x : Real => 1 + d*x) d t := by
  simpa only [zero_add, mul_one] using
    (hasDerivAt_const t (1 : Real)).add ((hasDerivAt_id' t).const_mul d)

theorem dJ (h : -1 < t) : HasDerivAt J (rate t) t := by
  have ha := (positive h).1
  have hb := (positive h).2.1
  have hc := (positive h).2.2
  have a : HasDerivAt A 1 t := by simpa [A] using affine 1 t
  have b : HasDerivAt B (5/8) t := affine _ _
  have c : HasDerivAt C (3/4) t := affine _ _
  have d := (((a.log ha.ne').const_mul (1/4 : Real)).add
    ((b.log hb.ne').const_mul (4/5 : Real))).sub (c.log hc.ne')
  convert d using 1
  unfold rate
  field_simp
  unfold A B C
  ring

theorem dF (h : -1 < t) : HasDerivAt F (slope t) t := by
  have ha := (positive h).1
  have hb := (positive h).2.1
  have a : HasDerivAt A 1 t := by simpa [A] using affine 1 t
  have b : HasDerivAt B (5/8) t := affine _ _
  have da := a.rpow_const (p := (5/4 : Real)) (Or.inl ha.ne')
  have db := b.rpow_const (p := (1/5 : Real)) (Or.inl hb.ne')
  have d := da.sub ((hasDerivAt_const t (1 : Real)).add
    (((hasDerivAt_id' t).const_mul (5/4 : Real)).mul db))
  convert d using 1
  unfold slope lhs
  norm_num only [show (5/4 : Real)-1 = 1/4 by norm_num,
    show (1/5 : Real)-1 = -(4/5) by norm_num, Real.rpow_neg hb.le]
  rw [show (B t) ^ (1/5 : Real) = B t / (B t) ^ (4/5 : Real) by
    have eq := Real.rpow_sub hb 1 (4/5 : Real)
    rw [Real.rpow_one, show (1 : Real)-4/5 = 1/5 by norm_num] at eq
    exact eq]
  have hp := Real.rpow_pos_of_pos hb (4/5 : Real)
  field_simp
  unfold B C
  ring

theorem rise {f g : Real -> Real} {a b : Real} (ha : -1 < a) (ab : a < b)
    (d : forall x, -1 < x -> HasDerivAt f (g x) x)
    (pos : forall x, a < x -> x < b -> 0 < g x) : f a < f b := by
  have cont : ContinuousOn f (Icc a b) :=
    fun x hx => (d x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have mv := exists_hasDerivAt_eq_slope f g ab cont (fun x hx => d x (lt_trans ha hx.1))
  apply mv.elim
  intro x z
  have p := pos x z.1.1 z.1.2
  rw [z.2] at p
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ab)).mp p)

theorem ratePos (h : -1 < t) (ne : Ne t 0) : 0 < rate t := by
  have ha := (positive h).1
  have hb := (positive h).2.1
  have hc := (positive h).2.2
  unfold rate
  positivity

theorem logRatio (h : -1 < t) : J t = Real.log (lhs t) - Real.log (C t) := by
  have ha := (positive h).1
  have hb := (positive h).2.1
  unfold J lhs
  rw [Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow ha, Real.log_rpow hb]

theorem leftSlope (h : -1 < t) (ht : t < 0) : slope t < 0 := by
  have low := rise h ht (f := J) (g := rate) (fun _ => dJ)
    (fun _ hx neg => ratePos (lt_trans h hx) neg.ne)
  have zero : J 0 = 0 := by norm_num [J,A,B,C]
  rw [zero, logRatio h, sub_neg] at low
  have ha := (positive h).1
  have hb := (positive h).2.1
  have hc := (positive h).2.2
  have hl : 0 < lhs t := mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have lt := (Real.log_lt_log_iff hl hc).mp low
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr lt))
    (Real.rpow_pos_of_pos hb _)

theorem rightSlope (ht : 0 < t) : 0 < slope t := by
  have h : -1 < t := by linarith
  have high := rise (by norm_num) ht (f := J) (g := rate) (fun _ => dJ)
    (fun _ hx _ => ratePos (by linarith) hx.ne')
  have zero : J 0 = 0 := by norm_num [J,A,B,C]
  rw [zero, logRatio h, sub_pos] at high
  have ha := (positive h).1
  have hb := (positive h).2.1
  have hc := (positive h).2.2
  have hl : 0 < lhs t := mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have lt := (Real.log_lt_log_iff hc hl).mp high
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr lt)) (Real.rpow_pos_of_pos hb _)

theorem atZero : F 0 = 0 := by norm_num [F,A]

theorem strict (h : -1 < t) (ne : Ne t 0) : 0 < F t := by
  rcases lt_or_gt_of_ne ne with neg | pos
  { have cmp := rise h neg (f := fun x => -F x) (g := fun x => -slope x)
      (fun _ hx => (dF hx).neg) (fun _ hx hi => neg_pos.mpr (leftSlope (lt_trans h hx) hi))
    simpa only [atZero, neg_lt_neg_iff] using cmp }
  have cmp := rise (by norm_num) pos (f := F) (g := slope) (fun _ => dF)
    (fun _ hx _ => rightSlope hx)
  rwa [atZero] at cmp

def exactRatio (t : Real) := A t ^ (5/4 : Real)
def numerical (t : Real) := 1 + 5/4*t*B t ^ (1/5 : Real)

theorem ordered (h : -1 < t) (ne : Ne t 0) : numerical t < exactRatio t :=
  sub_pos.mp (strict h ne)

theorem physical {s : Real} (h : -1 < t) (ne : Ne t 0) (valid : 0 < numerical t) :
    (0 < s -> (numerical t) ^ (1/s) < (exactRatio t) ^ (1/s)) /\
    (s < 0 -> (exactRatio t) ^ (1/s) < (numerical t) ^ (1/s)) := by
  constructor
  { intro hs
    exact Real.rpow_lt_rpow valid.le (ordered h ne) (one_div_pos.mpr hs) }
  intro hs
  exact Real.rpow_lt_rpow_of_neg valid (ordered h ne) (one_div_neg.mpr hs)

-- The exact branch and the internal stage can be positive while the
-- numerical update leaves the domain of a positive power coordinate.
theorem failedDecode :
    0 < exactRatio (-99/100) /\ 0 < B (-99/100) /\ numerical (-99/100) < 0 := by
  have ok := positive (by norm_num : (-1 : Real) < -99/100)
  have small : (81/100 : Real)^5 < B (-99/100) := by norm_num [B]
  have low := Real.rpow_lt_rpow (by norm_num) small (by norm_num : (0 : Real) < 1/5)
  rw [<- Real.rpow_natCast_mul (by norm_num : (0 : Real) <= 81/100),
      show ((5 : Nat) : Real)*(1/5) = 1 by norm_num, Real.rpow_one] at low
  refine And.intro (Real.rpow_pos_of_pos ok.1 _) (And.intro ok.2.1 ?_)
  unfold numerical
  linarith

#print axioms positive
#print axioms affine
#print axioms rise
#print axioms ratePos
#print axioms logRatio
#print axioms leftSlope
#print axioms rightSlope
#print axioms atZero
#print axioms ordered
#print axioms physical
#print axioms failedDecode
#print axioms dJ
#print axioms dF
#print axioms strict
end
end FiniteSign
