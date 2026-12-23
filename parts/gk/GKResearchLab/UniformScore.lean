import GKResearchLab.OrderLaw
import Mathlib.Probability.Independence.Basic
import GKResearchLab.GapCDF

/-!
# Uniform samples of increasing size

Sorting gives constant density on the ordered cube region. Translation and
dilation give the distribution of each internal gap's complement. Together
these two facts verify the marginal assumptions of the score argument.
The row law is required separately at every size. The rows may share points.

For the classical joint laws, see A. DasGupta, Finite Sample Theory of Order
Statistics and Extremes, Example 6.2 and Theorem 6.6(b), PDF pp. 3 and 13,
https://www.stat.purdue.edu/~dasgupta/orderstats.pdf
-/

open MeasureTheory MeasureTheory.Measure Set Filter
open GK.LogMetric

noncomputable section
namespace GapVolume
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {W : Type} [MeasurableSpace W] {mu : Measure W}
variable {n : Nat}

/-- Keep the n entries and set all subsequent coordinates to zero. -/
def extend (x : Row n) (i : Nat) : Real :=
  if h : i < n then x (Fin.mk i h) else 0

/-- Sorting a uniform row weights ordered volume by the number of permutations. -/
theorem ordered_law (x : W -> Row n)
    (law : MeasurePreserving x mu (volume.restrict (cube n))) (S : Set (Row n))
    (hS : MeasurableSet S) :
    mu {a | S (sorted (x a))} =
      (Fintype.card (Perm n) : ENNReal) * volume {v | And (ordered n 1 v) (S v)} := by
  have ms := meas_sort hS
  have e := law.measure_preimage ms.nullMeasurableSet
  rw [Measure.restrict_apply ms, inter_comm] at e
  exact e.trans (order_volume S hS)

/-- Almost every sorted row is ordered and lies in the unit interval up to its length. -/
theorem sample (x : W -> Row n)
    (law : MeasurePreserving x mu (volume.restrict (cube n))) :
    Filter.Eventually (fun a => OrderedUnitSample n (extend (sorted (x a)))) (ae mu) := by
  have hx : Filter.Eventually (fun a => cube n (x a)) (ae mu) := by
    rw [ae_iff]
    exact (law.measure_preimage meas_cube.compl.nullMeasurableSet).trans (by
      rw [Measure.restrict_apply meas_cube.compl, compl_inter_self, measure_empty])
  apply hx.mono
  intro a ha
  constructor
  case left =>
    intro i hi j hj hij
    change i < n at hi
    change j < n at hj
    simp only [extend, dif_pos hi, dif_pos hj]
    exact Tuple.monotone_sort (x a) (show Fin.mk i hi <= Fin.mk j hj from hij)
  case right =>
    intro i hi
    change i < n at hi
    simp only [extend, dif_pos hi]
    exact ha _

variable [IsProbabilityMeasure mu]

/-- Every row has the uniform product law on its unit cube. Rows need
    not be independent, so shared prefixes are permitted. -/
theorem uniform_score (x : forall n : Nat, W -> Row n)
    (law : forall n, MeasurePreserving (x n) mu (volume.restrict (cube n)))
    (L : W -> Real) :
    Not (Filter.Eventually (fun a =>
      Tendsto (fun n => score n (spacing (extend (sorted (x n a))))) atTop (nhds (L a))) (ae mu)) := by
  apply sorted_no_ae_limit_of_cdf (fun n a => extend (sorted (x n a)))
    (fun n => sample _ (law n)) _ _ L
  case _ =>
    intro n i hi
    have h := Finset.mem_range.mp hi
    have hl : i < n := by omega
    have hr : i + 1 < n := by omega
    simp only [spacing, extend, dif_pos hl, dif_pos hr]
    have ms := meas_sort.comp (law n).measurable
    exact ((measurable_pi_apply (Fin.mk (i+1) hr)).comp ms).sub
      ((measurable_pi_apply (Fin.mk i hl)).comp ms)
  case _ =>
    intro n i hi t ht hu
    have h := Finset.mem_range.mp hi
    have hl : i < n := by omega
    have hr : i + 1 < n := by omega
    simp only [spacing, extend, dif_pos hl, dif_pos hr]
    exact gap_cdf (fun a => sorted (x n a)) _ (ordered_law _ (law n))
      (Fin.mk i hl) (Fin.mk (i+1) hr) rfl t ht hu

/-- Successive prefixes of a single independent sequence of uniform points. -/
theorem iid_score (x : Nat -> W -> Real)
    (hi : ProbabilityTheory.iIndepFun x mu)
    (hu : forall i, MeasurePreserving (x i) mu (volume.restrict (Icc 0 1)))
    (L : W -> Real) :
    Not (Filter.Eventually (fun a => Tendsto (fun n =>
      score n (spacing (extend (sorted (fun i : Fin n => x i.val a)))))
        atTop (nhds (L a))) (ae mu)) := by
  apply uniform_score (fun n a (i : Fin n) => x i.val a) _ L
  intro n
  constructor
  case measurable => exact measurable_pi_lambda _ (fun i => (hu i.val).measurable)
  case map_eq =>
    have h : ProbabilityTheory.iIndepFun (fun i : Fin n => x i.val) mu :=
      hi.precomp Fin.val_injective
    have e := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i : Fin n => (hu i.val).measurable.aemeasurable)).mp h
    have c : cube n = Set.pi Set.univ (fun _ => Icc (0 : Real) 1) := by
      ext y
      simp only [cube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    rw [e, c]
    change Measure.pi (fun i : Fin n => mu.map (x i.val)) =
      (Measure.pi (fun _ : Fin n => (volume : Measure Real))).restrict _
    rw [Measure.restrict_pi_pi]
    exact congrArg Measure.pi (funext fun i => (hu i.val).map_eq)

end GapVolume
