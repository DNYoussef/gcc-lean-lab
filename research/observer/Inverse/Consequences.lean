import Inverse.HiddenShape
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! What is identifiable in the sampled metric, and what is left
undetermined even by exact observations along an entire interval. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Consequences
open Observer.Loop Observer.Price Observer.Intrinsic Observer.CausalCost

/-- Choose three auxiliary labels for each off-diagonal pair and
reconstruct its price from the ten loop bills on these five labels. -/
theorem loop_near {V : Type} {D E : V -> V -> Real} {B : V -> V -> V -> Real}
    {e : Real} (he : 0 <= e) (metric : MetricTable D) (data : Fits B D e)
    (diag : forall x, E x x = 0)
    (test : forall x y, Ne x y -> exists p : Fin 5 -> V,
      Function.Injective p /\ p 0 = x /\ p 1 = y /\ E x y = estimate B p) :
    Near E D (7*e/3) := by
  intro x y
  by_cases eq : x = y
  . rw [eq,diag,metric.zero,sub_self,abs_zero]
    positivity
  apply (test x y eq).elim
  intro p h
  have bound := error_bound metric.sym data p h.1
  rwa [h.2.1,h.2.2.1,<- h.2.2.2] at bound

/-- If the two candidates are priced 1 and 2 and a total reading can
err by 1/2, the extra high-case broadcast price is exactly 3. -/
theorem half_unit :
    (forall j, forall P : Plan (Fin 5) 1 j, P.src = 0 -> Local P ->
      Reads P 1 -> Reads P 2 -> separates P 0 1 1 2 (1/2) ->
      3 <= bill 0 1 P 2 - 2) /\
    (let Q := Price.test (0 : Fin 5) 1 2 2
     Local Q /\ Reads Q 1 /\ Reads Q 2 /\ separates Q 0 1 1 2 (1/2) /\
      bill 0 1 Q 1 = 3 /\ bill 0 1 Q 2 = 5) := by
  have k : need 1 2 (1/2) = 2 := by norm_num [need]
  have h := broadcast (a := (0:Fin 5)) (b := 1) (c := 2) (lo := 1) (hi := 2)
    (e := 1/2) (by decide) (by decide) (by decide) le_rfl
    (by norm_num) le_rfl (by norm_num)
  dsimp only at h
  rw [k] at h
  refine And.intro ?_ (And.intro h.2.1.1 (And.intro h.2.1.2.1
    (And.intro h.2.1.2.2 (And.intro h.2.2.1 ?_))))
  . intro j P src loc r s sep
    have u := h.1 j P src loc r s sep
    norm_num at u
    exact u
  . dsimp only
    rw [test_bill (by decide) (by decide) (by decide),
        test_bill (by decide) (by decide) (by decide)]
    norm_num

/-- Compare observations along an interval with direct Euclidean
distances in a plane and angular distances on the unit sphere. -/
theorem same_arc {s t : Real} (hs : Membership.mem (Set.Icc 0 Real.pi) s)
    (ht : Membership.mem (Set.Icc 0 Real.pi) t) :
    dist s t = dist (s : Complex) (t : Complex) /\
    dist s t = Real.arccos (Real.cos s * Real.cos t + Real.sin s * Real.sin t) := by
  constructor
  . simp [Complex.dist_eq, <- Complex.ofReal_sub, Real.dist_eq]
  . rw [Real.dist_eq, <- Real.cos_sub, <- Real.cos_abs (s-t)]
    exact (Real.arccos_cos (abs_nonneg _) (abs_le.mpr (by
      constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2]))).symm

theorem ambient_dimensions :
    Module.finrank Real Real = 1 /\ Module.finrank Real Complex = 2 := by
  exact And.intro (by simp) Complex.finrank_real_complex

/-- The same interval of observed points lies in either ambient set.
The subspace distances are inherited from the same real line. -/
theorem ambient_topology :
    let S := Set.Icc (0 : Real) 1
    let U := Set.union S (Set.Icc (2 : Real) 3)
    Set.Subset S U /\ IsPreconnected S /\ Not (IsPreconnected U) := by
  intro S U
  refine And.intro (fun _ h => Or.inl h) (And.intro isPreconnected_Icc ?_)
  intro h
  have k := h.ordConnected.out' (show Membership.mem U 1 from Or.inl (by
    norm_num [S])) (show Membership.mem U 2 from Or.inr (by norm_num))
    (show Membership.mem (Set.Icc (1 : Real) 2) (3/2) by norm_num)
  rcases k with l | r
  . norm_num [S] at l
  . norm_num at r

end Observer.Consequences
