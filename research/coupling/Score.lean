import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Real
noncomputable section
namespace EntropyTransport
set_option autoImplicit false

def score (m u : Real) := u * (log (u^2) - log m)

theorem score_point {m u : Real} (hm : 0 < m) (hu : 0 < u) :
    m * (score m u)^2 <= (u^2-m)^2 := by
  let v := sqrt m
  have hv : 0 < v := sqrt_pos.mpr hm
  have vm : v^2 = m := sq_sqrt hm.le
  let z := log (u/v)
  have a : z^2 <= (sinh z)^2 := by
    rcases le_total 0 z with h | h
    . nlinarith [self_le_sinh_iff.mpr h]
    . nlinarith [sinh_le_self_iff.mpr h]
  have e : v * score m u = (2*v*u)*z := by
    unfold score z
    rw [log_div hu.ne' hv.ne', <- vm, log_pow, log_pow]
    norm_num
    ring
  have s : (2*v*u)*sinh z = u^2-m := by
    unfold z
    rw [Real.sinh_eq, exp_neg, exp_log (by positivity : 0 < u/v), <- vm]
    field_simp
  rw [show m * (score m u)^2 = (v * score m u)^2 by rw [mul_pow, vm], e, <- s, mul_pow (2*v*u) z, mul_pow (2*v*u) (sinh z)]
  exact mul_le_mul_of_nonneg_left a (sq_nonneg _)

variable {I : Type} [Fintype I]

def moment (p U : I -> Real) := univ.sum (fun i => p i * (U i)^2)

theorem score_bound (p U : I -> Real) (hp : forall i, 0 <= p i)
    (one : univ.sum p = 1) {a b : Real} (ha : 0 < a)
    (bounds : forall i, And (a <= U i) (U i <= b)) :
    moment p (fun i => score (moment p U) (U i)) <= (b-a)^2 := by
  let m := moment p U
  have lo (i : I) : a^2 <= (U i)^2 := by nlinarith [(bounds i).1]
  have hi (i : I) : (U i)^2 <= b^2 := by nlinarith [(bounds i).1, (bounds i).2]
  have hm : 0 < m := by
    have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (lo i) (hp i))
    rw [<- sum_mul, one, one_mul] at h
    exact lt_of_lt_of_le (by positivity) h
  apply le_of_mul_le_mul_left _ hm
  change m * univ.sum (fun i => p i * (score m (U i))^2) <= _
  rw [mul_sum]
  calc
    _ <= univ.sum (fun i => (a^2+b^2-2*m)*(p i * (U i)^2) + (m^2-a^2*b^2)*p i) := by
      apply sum_le_sum
      intro i _
      have h := score_point hm (ha.trans_le (bounds i).1)
      have k := mul_nonneg (sub_nonneg.mpr (hi i)) (sub_nonneg.mpr (lo i))
      have h1 := mul_le_mul_of_nonneg_left h (hp i)
      have h2 := mul_nonneg (hp i) k
      linear_combination h1 + h2
    _ <= _ := by
      rw [sum_add_distrib, <- mul_sum, <- mul_sum, one]
      change (a^2+b^2-2*m)*m + (m^2-a^2*b^2)*1 <= m*(b-a)^2
      nlinarith [sq_nonneg (m-a*b)]

/-- Entropy of squared values, with unnormalized field. -/
def entropy (p U : I -> Real) :=
  univ.sum (fun i => p i * ((U i)^2 * log ((U i)^2))) -
  moment p U * log (moment p U)

def slide (G D : I -> Real) (t : Real) (i : I) := G i + t * D i

def rate (p U D : I -> Real) :=
  2 * univ.sum (fun i => p i * score (moment p U) (U i) * D i)

private theorem dlogprod {u : Real -> Real} {t d : Real}
    (hd : HasDerivAt u d t) (h : 0 < u t) :
    HasDerivAt (fun s => u s * log (u s)) (d * (log (u t)+1)) t := by
  have r := hd.mul (hd.log h.ne')
  rw [show d * log (u t) + u t * (d / u t) = d * (log (u t)+1) by
    field_simp] at r
  exact r

theorem entropy_rate (p G D : I -> Real) (t : Real)
    (pos : forall i, 0 < slide G D t i) (hm : 0 < moment p (slide G D t)) :
    HasDerivAt (fun s => entropy p (slide G D s)) (rate p (slide G D t) D) t := by
  let U := slide G D t
  let v := fun i => 2*U i * D i
  have q (i : I) : HasDerivAt (fun s => (slide G D s i)^2) (v i) t := by
    have h : HasDerivAt (fun s => slide G D s i) (D i) t := by
      simpa [slide] using (((hasDerivAt_id' t).mul_const (D i)).const_add (G i))
    simpa [v,U] using h.pow 2
  have d : HasDerivAt (fun s => moment p (slide G D s))
      (univ.sum (fun i => p i * v i)) t :=
    HasDerivAt.fun_sum (A := fun i s => p i * (slide G D s i)^2)
      (fun i _ => (q i).const_mul (p i))
  have e := HasDerivAt.fun_sum (u := univ)
    (A := fun i s => p i * ((slide G D s i)^2 * log ((slide G D s i)^2)))
    (A' := fun i => p i * (v i * (log ((U i)^2)+1)))
    (fun i _ => (dlogprod (q i) (pow_pos (pos i) 2)).const_mul (p i))
  have z := e.sub (dlogprod d hm)
  have eq : rate p U D =
      univ.sum (fun i => p i * (v i * (log ((U i)^2)+1))) -
      univ.sum (fun i => p i * v i) * (log (moment p U)+1) := by
    unfold rate
    rw [mul_sum, sum_mul, <- sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold score v
    ring
  rw [eq]
  exact z

theorem speed (p U D : I -> Real) (hp : forall i, 0 <= p i)
    (one : univ.sum p = 1) {a b : Real} (ha : 0 < a)
    (bounds : forall i, And (a <= U i) (U i <= b)) :
    (rate p U D)^2 <= 4 * (b-a)^2 * moment p D := by
  let S := fun i => score (moment p U) (U i)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => sqrt (p i)*S i)
    (fun i => sqrt (p i)*D i)
  have z (i : I) (x y : Real) :
      sqrt (p i)*x * (sqrt (p i)*y) = p i*x*y := by
    rw [mul_mul_mul_comm, <- sq, sq_sqrt (hp i), mul_assoc]
  simp only [z, mul_pow, sq_sqrt (hp _)] at h
  have d : 0 <= moment p D := sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have bnd := le_trans h (mul_le_mul_of_nonneg_right (score_bound p U hp one ha bounds) d)
  unfold rate
  rw [mul_pow, mul_assoc, show (2:Real)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left bnd (by norm_num)

/-- Coupled values in the same positive interval. The cost depends on its
    width, not on the absolute level of the two fields. -/
theorem transport (p F G : I -> Real) (hp : forall i, 0 <= p i)
    (one : univ.sum p = 1) {a b : Real} (ha : 0 < a)
    (f : forall i, And (a <= F i) (F i <= b))
    (g : forall i, And (a <= G i) (G i <= b)) :
    (entropy p F - entropy p G)^2 <= 4 * (b-a)^2 * moment p (fun i => F i - G i) := by
  let D := fun i => F i - G i
  let U := slide G D
  have bounds (t : Real) (ht : Membership.mem (Set.Icc 0 1) t) (i : I) :
      And (a <= U t i) (U t i <= b) := by
    change And (a <= G i + t*(F i - G i)) (G i + t*(F i - G i) <= b)
    constructor
    . nlinarith [mul_le_mul_of_nonneg_left (f i).1 ht.1,
                 mul_le_mul_of_nonneg_left (g i).1 (sub_nonneg.mpr ht.2)]
    . nlinarith [mul_le_mul_of_nonneg_left (f i).2 ht.1,
                 mul_le_mul_of_nonneg_left (g i).2 (sub_nonneg.mpr ht.2)]
  have der (t : Real) (ht : Membership.mem (Set.Icc 0 1) t) :
      HasDerivAt (fun s => entropy p (U s)) (rate p (U t) D) t := by
    have pos (i : I) := ha.trans_le (bounds t ht i).1
    apply entropy_rate p G D t pos
    have h := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (show a^2 <= (U t i)^2 by
        nlinarith [(bounds t ht i).1]) (hp i))
    rw [<- sum_mul, one, one_mul] at h
    exact lt_of_lt_of_le (by positivity) h
  have pick := exists_hasDerivAt_eq_slope
    (fun s => entropy p (U s)) (fun s => rate p (U s) D) (zero_lt_one : (0:Real) < 1)
    (fun s hs => (der s hs).continuousAt.continuousWithinAt)
    (fun s hs => der s (Set.Ioo_subset_Icc_self hs))
  let t := pick.choose
  have ht := pick.choose_spec.1
  have he : rate p (U t) D = (entropy p (U 1) - entropy p (U 0)) / (1 - 0) :=
    pick.choose_spec.2
  have h := speed p (U t) D hp one ha (bounds t (Set.Ioo_subset_Icc_self ht))
  have h0 : U 0 = G := by funext i; simp [U, slide]
  have h1 : U 1 = F := by funext i; simp [U, slide, D]
  rw [he, h0, h1, sub_zero, div_one] at h
  exact h

end EntropyTransport
#print axioms EntropyTransport.score_point
#print axioms EntropyTransport.score_bound
#print axioms EntropyTransport.entropy_rate
#print axioms EntropyTransport.speed
#print axioms EntropyTransport.transport
