import Cells
import Rule

set_option autoImplicit false
noncomputable section
open Observer.Decision
open scoped Classical

namespace PaidObservation

/-- Keep just endpoints and midpoints of adjacent endpoints. -/
def samples (e : Finset Real) : Finset Real :=
  (Union.union e ((e.product e).image (fun p => (p.1 + p.2) / 2))).filter (Cells.probe e)

theorem sampled {e : Finset Real} {z : Real} (h : Cells.probe e z) :
    Membership.mem (samples e) z := by
  refine Finset.mem_filter.mpr (And.intro ?_ h)
  cases h with
  | inl he => exact Finset.mem_union_left _ he
  | inr gap =>
    cases gap; rename_i a gap
    cases gap; rename_i b hab
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr (Exists.intro (a,b)
      (And.intro (Finset.mem_product.mpr (And.intro hab.1 hab.2.1)) hab.2.2.2.2.symm))

variable {W I A : Type} [Fintype W]
variable (mu : I -> W -> Real) (err : I -> Real)

def survivors (s : W -> Prop) (i : I) : List (W -> Prop) :=
  let e := Cells.edges (Finset.univ.filter s) (fun w => mu i w - err i)
    (fun w => mu i w + err i)
  ((samples e).filter (fun z => Exists fun w => after s mu err i z w)).toList.map
    (after s mu err i)

theorem exact_states (s : W -> Prop) (i : I) (u : W -> Prop) :
    Membership.mem (survivors mu err s i) u <->
    Exists fun y => (Exists fun w => after s mu err i y w) /\ u = after s mu err i y := by
  simp only [survivors, List.mem_map, Finset.mem_toList, Finset.mem_filter]
  constructor
  . intro hit
    cases hit; rename_i z hz
    exact Exists.intro z (And.intro hz.1.2 hz.2.symm)
  . intro hit
    cases hit; rename_i y hy
    have eq (t : Real) : Cells.survives (Finset.univ.filter s)
        (fun w => mu i w - err i) (fun w => mu i w + err i) t =
        after s mu err i t := by
      rw [Cells.measurement]
      funext w
      simp [after]
    have h := hy.1
    rw [<- eq y] at h
    cases Cells.represent h; rename_i z hz
    have same := hz.2
    rw [eq y, eq z] at same
    refine Exists.intro z (And.intro (And.intro (sampled hz.1) ?_) (hy.2.trans same).symm)
    rw [<- same]
    exact hy.1

def finiteModel (price : I -> Real) (paid : forall i, 0 <= price i)
    (loss : A -> W -> Real) : Model W I A where
  mu := mu
  err := err
  price := price
  paid := paid
  loss := loss
  states := survivors mu err
  covers := exact_states mu err

variable [Nonempty W] [Fintype A] [Nonempty A]

/-- Least budget for all real readings, using only the finite probe list. -/
theorem finite_optimal (price : I -> Real) (paid : forall i, 0 <= price i)
    (loss : A -> W -> Real) (n : Nat) (menu : List I) (s : W -> Prop) :
    IsLeast (setOf (search (act loss) mu err price n (Membership.mem menu) s))
      (plan (finiteModel mu err price paid loss) n menu s) := by
  have eq := sharp (finiteModel mu err price paid loss) n menu s
  exact And.intro ((eq _).mp le_rfl) (fun b hb => (eq b).mpr hb)

#print axioms PaidObservation.exact_states
#print axioms PaidObservation.finite_optimal
end PaidObservation
