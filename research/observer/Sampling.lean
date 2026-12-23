import Reference
import Mathlib.Probability.Moments.SubGaussian

/-! Finite independent readouts of the reference correlation.
Each trial is a bounded real variable with the stipulated mean.
No assumption that a single trial equals the mean. -/
set_option autoImplicit false
noncomputable section
namespace QuantumInfo.Sampling
open MeasureTheory ProbabilityTheory QuantumInfo.Reference
variable {O : Type} [MeasurableSpace O] {mu : Measure O} [IsProbabilityMeasure mu]
  {n : Nat} {X : Fin n -> O -> Real}

def total (X : Fin n -> O -> Real) (w : O) :=
  Finset.univ.sum fun i => X i w

/-- Two-sided Hoeffding bound for the sum, expressed per trial. -/
theorem tail (hn : 0 < n) (ind : iIndepFun X mu)
    (meas : forall i, Measurable (X i))
    (bounded : forall i w, Membership.mem (Set.Icc (-1 : Real) 1) (X i w))
    (m : Real) (avg : forall i, integral mu (X i) = m)
    (d : Real) (hd : 0 <= d) :
    mu.real (setOf fun w => n*d <= abs (total X w - n*m)) <=
      2 * Real.exp (-(n:Real)*d^2/2) := by
  let Y := fun i w => X i w - m
  have sep : iIndepFun Y mu :=
    ind.comp (fun _ x => x - m) (fun _ => measurable_id.sub_const m)
  have sub : forall i, HasSubgaussianMGF (Y i) 1 mu := by
    intro i
    have mx : AEMeasurable (X i) mu := (meas i).aemeasurable
    have r := hasSubgaussianMGF_of_mem_Icc mx
      (Filter.Eventually.of_forall (bounded i))
    rw [avg] at r
    norm_num at r
    exact r
  let Z := fun w => total X w - n*m
  have sum : HasSubgaussianMGF Z (n : NNReal) mu := by
    have u := HasSubgaussianMGF.sum_of_iIndepFun sep (c := fun _ => 1)
      (s := Finset.univ) (fun i _ => sub i)
    simpa [Z, total, Y, Finset.sum_sub_distrib] using u
  have nn : 0 <= (n:Real)*d := by positivity
  have up := sum.measure_ge_le nn
  have down := sum.neg.measure_ge_le nn
  have pos : 0 < (n:Real) := by exact_mod_cast hn
  have e : -((n:Real)*d)^2 / (2 * ((n:NNReal):Real)) = -(n:Real)*d^2/2 := by
    push_cast
    field_simp
  rw [e] at up down
  have incl : Subset (setOf fun w => n*d <= abs (total X w - n*m))
      (Union.union (setOf fun w => n*d <= Z w) (setOf fun w => n*d <= (-Z) w)) := by
    intro w hw
    change (n:Real)*d <= abs (Z w) at hw
    exact le_abs.mp hw
  rw [two_mul]
  exact (measureReal_mono incl).trans
    ((measureReal_union_le _ _).trans (add_le_add up down))

/-- Use nominal predictions a and b even if the true mean m differs
from a. Only the error of the true candidate needs to be controlled. -/
theorem with_bias (hn : 0 < n) (ind : iIndepFun X mu)
    (meas : forall i, Measurable (X i))
    (bounded : forall i w, Membership.mem (Set.Icc (-1 : Real) 1) (X i w))
    (m a b eps : Real) (avg : forall i, integral mu (X i) = m)
    (bias : abs (m-a) <= eps) (gap : eps <= abs (a-b)/2) :
    mu.real (setOf fun w => abs (total X w - n*b) <= abs (total X w - n*a)) <=
      2 * Real.exp (-(n:Real) * (abs (a-b)/2 - eps)^2 / 2) := by
  apply le_trans _ (tail hn ind meas bounded m avg _ (sub_nonneg.mpr gap))
  refine measureReal_mono ?_
  intro w hw
  change abs (total X w - n*b) <= abs (total X w - n*a) at hw
  change (n:Real) * (abs (a-b)/2 - eps) <= abs (total X w - n*m)
  have t := abs_sub_le ((n:Real)*a) (total X w) ((n:Real)*b)
  rw [<- mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm _ (total X w)] at t
  have u := abs_sub_le (total X w) ((n:Real)*m) ((n:Real)*a)
  rw [<- mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:Real) <= n)] at u
  linarith [mul_le_mul_of_nonneg_left bias (Nat.cast_nonneg n : (0:Real) <= n)]

/-- Conservative error bound for choosing the closer of two predicted
correlations. Count ties as errors. R is the true candidate. -/
theorem wrong_choice (R S C : PairOp) (hn : 0 < n) (ind : iIndepFun X mu)
    (meas : forall i, Measurable (X i))
    (bounded : forall i w, Membership.mem (Set.Icc (-1 : Real) 1) (X i w))
    (avg : forall i, integral mu (X i) = signal R C K K) :
    mu.real (setOf fun w =>
      abs (total X w - n * signal S C K K) <= abs (total X w - n * signal R C K K)) <=
      2 * Real.exp (-(n:Real) * ((contrast R - contrast S) * contrast C)^2 / 8) := by
  let a := signal R C K K
  let b := signal S C K K
  have eq : -(n:Real) * (abs (a-b)/2)^2 / 2 =
      -(n:Real) * ((contrast R - contrast S) * contrast C)^2 / 8 := by
    rw [div_pow, sq_abs]
    unfold a b
    rw [factor, factor, sub_mul]
    ring
  rw [<- eq]
  simpa only [sub_zero] using
    with_bias hn ind meas bounded a a b 0 avg (by simp) (by positivity)

end QuantumInfo.Sampling
