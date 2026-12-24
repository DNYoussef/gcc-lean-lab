import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MovingBalance
open Set
noncomputable section
variable {a b k s t : Real} {u v y z : Real -> Real}

def ratio (u v : Real -> Real) (t : Real) := v t / u t

theorem quotient (du : HasDerivAt u (v t) t)
    (dv : HasDerivAt v (k*t*u t) t) (nz : Ne (u t) 0) :
    HasDerivAt (ratio u v) (k*t - (ratio u v t)^2) t := by
  unfold ratio
  convert dv.fun_div du nz using 1
  field_simp

structure Linear (a b k s : Real) (u v : Real -> Real) : Prop where
  start : u a = 1
  slope : v a = s
  du : forall t, Membership.mem (Icc a b) t -> HasDerivAt u (v t) t
  dv : forall t, Membership.mem (Icc a b) t -> HasDerivAt v (k*t*u t) t

structure Solves (a b k s : Real) (y : Real -> Real) : Prop where
  start : y a = s
  rate : forall t, Membership.mem (Icc a b) t -> HasDerivAt y (k*t-(y t)^2) t

theorem positive (L : Linear a b k s u v) (ha : 0 <= a) (hk : 0 <= k)
    (hs : 0 < s) (ht : Membership.mem (Icc a b) t) : 0 < u t /\ 0 < v t := by
  have pd (x : Real) (hx : Membership.mem (Icc a b) x) :
      HasDerivAt (fun w => u w * v w) (v x^2 + k*x*(u x)^2) x := by
    convert (L.du x hx).fun_mul (L.dv x hx) using 1
    ring
  have mono : MonotoneOn (fun w => u w * v w) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun x hx => (pd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (pd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have xp := le_trans ha (interior_subset hx).1
    positivity
  have prod (x : Real) (hx : Membership.mem (Icc a b) x) : 0 < u x * v x := by
    have init : 0 < u a * v a := by rw [L.start,L.slope,one_mul]; exact hs
    exact lt_of_lt_of_le init (mono (left_mem_Icc.mpr (le_trans hx.1 hx.2)) hx hx.1)
  have pos : 0 < u t := by
    by_contra bad
    have cont : ContinuousOn u (Icc a t) :=
      fun x hx => (L.du x (Icc_subset_Icc_right ht.2 hx)).continuousAt.continuousWithinAt
    have hit := intermediate_value_Icc' ht.1 cont
      (show Membership.mem (Icc (u t) (u a)) 0 from
        And.intro (not_lt.mp bad) (by rw [L.start]; exact zero_le_one))
    apply hit.elim
    intro x hx
    have p := prod x (Icc_subset_Icc_right ht.2 hx.1)
    rw [hx.2, zero_mul] at p
    exact lt_irrefl _ p
  exact And.intro pos ((mul_pos_iff_of_pos_left pos).mp (prod t ht))

theorem bridge (L : Linear a b k s u v) (ha : 0 <= a) (hk : 0 <= k) (hs : 0 < s) :
    Solves a b k s (ratio u v) /\
    (forall t, Membership.mem (Icc a b) t -> 0 < ratio u v t) := by
  have p := fun t ht => positive L ha hk hs (t:=t) ht
  refine And.intro ?_ (fun t ht => div_pos (p t ht).2 (p t ht).1)
  refine { start := ?_, rate := fun t ht =>
    quotient (L.du t ht) (L.dv t ht) (p t ht).1.ne' }
  simp [ratio, L.start, L.slope]

-- Weight the squared gap using a lower bound for the sum of both solutions.
theorem unique (Y : Solves a b k s y) (Z : Solves a b k s z) :
    EqOn y z (Icc a b) := by
  intro t ht
  have c : ContinuousOn (fun x => y x + z x) (Icc a b) :=
    fun x hx => ((Y.rate x hx).fun_add (Z.rate x hx)).continuousAt.continuousWithinAt
  have ex := isCompact_Icc.exists_isMinOn (show (Icc a b).Nonempty from Exists.intro t ht) c
  let m := y ex.choose + z ex.choose
  let g := fun x => Real.exp (2*m*x) * (y x - z x)^2
  have dg (x : Real) (hx : Membership.mem (Icc a b) x) :
      HasDerivAt g (2*Real.exp (2*m*x)*(y x-z x)^2*(m-(y x+z x))) x := by
    convert ((hasDerivAt_id' x).const_mul (2*m)).exp.fun_mul
      (((Y.rate x hx).fun_sub (Z.rate x hx)).fun_pow 2) using 1
    norm_num
    ring
  have mono : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun x hx => (dg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dg x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have lo : m <= y x + z x := ex.choose_spec.2 (interior_subset hx)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr lo)
  have le := mono (left_mem_Icc.mpr (le_trans ht.1 ht.2)) ht ht.1
  have init : g a = 0 := by simp [g,Y.start,Z.start]
  rw [init] at le
  have eq : Real.exp (2*m*t) * (y t-z t)^2 = 0 :=
    le_antisymm le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp eq).resolve_left (Real.exp_pos _).ne'))

theorem reference (L : Linear a b k s u v) (ha : 0 <= a) (hk : 0 <= k)
    (hs : 0 < s) (Y : Solves a b k s y) : EqOn y (ratio u v) (Icc a b) :=
  unique Y (bridge L ha hk hs).1

end
end MovingBalance

#print axioms MovingBalance.quotient
#print axioms MovingBalance.positive
#print axioms MovingBalance.bridge
#print axioms MovingBalance.unique
#print axioms MovingBalance.reference
