import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Cells
open Finset
variable {W : Type} {s : Finset W} {lo hi : W -> Real} {y : Real}

def survives (s : Finset W) (lo hi : W -> Real) (y : Real) (w : W) :=
  Membership.mem s w /\ lo w <= y /\ y <= hi w

noncomputable def edges (s : Finset W) (lo hi : W -> Real) :=
  Union.union (s.image lo) (s.image hi)

-- Every edge is outside the open gap, so these are adjacent distinct edges.
def probe (E : Finset Real) (z : Real) :=
  Membership.mem E z \/ exists a b, Membership.mem E a /\ Membership.mem E b /\
    a < b /\ (forall e, Membership.mem E e -> e <= a \/ b <= e) /\ z = (a + b) / 2

theorem represent (possible : exists w, survives s lo hi y w) :
    exists z, probe (edges s lo hi) z /\ survives s lo hi y = survives s lo hi z := by
  let E := edges s lo hi
  have lower (w : W) (hw : Membership.mem s w) : Membership.mem E (lo w) :=
    mem_union_left _ (mem_image_of_mem lo hw)
  have upper (w : W) (hw : Membership.mem s w) : Membership.mem E (hi w) :=
    mem_union_right _ (mem_image_of_mem hi hw)
  by_cases hit : Membership.mem E y
  case pos => exact Exists.intro y (And.intro (Or.inl hit) rfl)
  apply possible.elim
  intro w live
  have hw := live.1
  have hl := live.2.1
  have hr := live.2.2
  let L := E.filter (fun e => e <= y)
  let R := E.filter (fun e => y <= e)
  have hlive : L.Nonempty := Exists.intro _ (mem_filter.mpr (And.intro (lower w hw) hl))
  have hrive : R.Nonempty := Exists.intro _ (mem_filter.mpr (And.intro (upper w hw) hr))
  let a := L.max' hlive
  let b := R.min' hrive
  have ha : Membership.mem E a /\ a <= y := mem_filter.mp (L.max'_mem hlive)
  have hb : Membership.mem E b /\ y <= b := mem_filter.mp (R.min'_mem hrive)
  have ay : a < y := lt_of_le_of_ne ha.2 (fun eq => hit (Eq.mp (congrArg (Membership.mem E) eq) ha.1))
  have yb : y < b := lt_of_le_of_ne hb.2 (fun eq => hit (Eq.mp (congrArg (Membership.mem E) eq.symm) hb.1))
  have gap (e : Real) (he : Membership.mem E e) : e <= a \/ b <= e := by
    rcases le_total e y with h | h
    case inl => exact Or.inl (L.le_max' e (mem_filter.mpr (And.intro he h)))
    case inr => exact Or.inr (R.min'_le e (mem_filter.mpr (And.intro he h)))
  refine Exists.intro ((a + b) / 2) (And.intro (Or.inr ?_) ?_)
  {
    exact Exists.intro a (Exists.intro b (And.intro ha.1 (And.intro hb.1
      (And.intro (lt_trans ay yb) (And.intro gap rfl)))))
  }
  {
    funext v
    apply propext
    unfold survives
    apply and_congr_right
    intro hv
    apply and_congr
    {
      rcases gap _ (lower v hv) with h | h <;> constructor <;> intro <;> linarith
    }
    {
      rcases gap _ (upper v hv) with h | h <;> constructor <;> intro <;> linarith

    }
  }

-- A continuation can depend on the surviving worlds, not on the reading.
theorem branches (P : (W -> Prop) -> Prop) :
    (forall t, (exists w, survives s lo hi t w) -> P (survives s lo hi t)) <->
    (forall t, probe (edges s lo hi) t -> (exists w, survives s lo hi t w) ->
      P (survives s lo hi t)) := by
  constructor
  case mp => exact fun h t _ => h t
  case mpr =>
    intro h t possible
    apply (represent possible).elim
    intro z hz
    rw [hz.2] at possible
    rw [hz.2]
    exact h z hz.1 possible

theorem measurement (mu : W -> Real) (r t : Real) :
    survives s (fun w => mu w - r) (fun w => mu w + r) t =
      (fun w => Membership.mem s w /\ abs (t - mu w) <= r) := by
  funext w
  apply propext
  unfold survives
  rw [abs_le]
  apply and_congr_right
  intro _
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

#print axioms measurement
#print axioms branches
#print axioms represent
end Cells
