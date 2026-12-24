import EveryCount
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace EveryCount
noncomputable section

def total (f : Bill) (p : Real) (i : Nat) := (f i).1 + p * (f i).2

def Optimal (f : Bill) (ok : Nat -> Prop) (p : Real) (i : Nat) :=
  ok i /\ forall j, ok j -> total f p i <= total f p j

variable {f : Bill} {i j : Nat} {p : Real}

private theorem cheaper (hp : 0 < p) (d : Dom f i j) : total f p i < total f p j := by
  have w : ((f i).1:Real) <= (f j).1 := by exact_mod_cast d.1
  have s : ((f i).2:Real) <= (f j).2 := by exact_mod_cast d.2.1
  unfold total
  rcases d.2.2 with u | v
  next =>
    have lt : ((f i).1:Real) < (f j).1 := by exact_mod_cast u
    exact add_lt_add_of_lt_of_le lt (mul_le_mul_of_nonneg_left s hp.le)
  next =>
    have lt : ((f i).2:Real) < (f j).2 := by exact_mod_cast v
    exact add_lt_add_of_le_of_lt w (mul_lt_mul_of_pos_left lt hp)

variable {accepted : Nat -> Prop}
variable (h : forall i : Nat, Membership.mem obligations i ->
  (accepted i <-> i = 57 \/ i = 455))
include h

private theorem choose (hp : 0 < p)
    (select : forall x, Covered reduced x /\ Covered literal x -> Covered f x) (j : Nat) :
    Optimal f accepted p j <->
      (j = 57 /\ total f p 57 <= total f p 455) \/
      (j = 455 /\ total f p 455 <= total f p 57) := by
  have goals := acceptGoals h
  constructor
  next =>
    intro win
    rcases rest h j win.1 with (rfl | rfl) | d
    next => exact Or.inl (And.intro rfl (win.2 455 goals.2))
    next => exact Or.inr (And.intro rfl (win.2 57 goals.1))
    next =>
      exfalso
      exact (select j d).elim
        (fun a => (not_lt.mpr (win.2 57 goals.1)) (cheaper hp a))
        (fun b => (not_lt.mpr (win.2 455 goals.2)) (cheaper hp b))
  next =>
    intro choice
    have best : accepted j /\ total f p j <= total f p 57 /\ total f p j <= total f p 455 := by
      rcases choice with a | b
      next => rw [a.1]; exact And.intro goals.1 (And.intro le_rfl a.2)
      next => rw [b.1]; exact And.intro goals.2 (And.intro b.2 le_rfl)
    refine And.intro best.1 ?_
    intro x ok
    rcases rest h x ok with (rfl | rfl) | d
    next => exact best.2.1
    next => exact best.2.2
    next =>
      exact (select x d).elim
        (fun a => best.2.1.trans (cheaper hp a).le)
        (fun b => best.2.2.trans (cheaper hp b).le)

theorem optima (hp : 0 < p) (j : Nat) :
    (Optimal reduced accepted p j <-> (j = 57 /\ p <= 17) \/ (j = 455 /\ 17 <= p)) /\
    (Optimal literal accepted p j <-> (j = 57 /\ p <= 176/9) \/ (j = 455 /\ 176/9 <= p)) := by
  rw [choose (f:=reduced) h hp (fun _ d => d.1),
      choose (f:=literal) h hp (fun _ d => d.2)]
  unfold total
  rw [bills.1,bills.2.1,bills.2.2.1,bills.2.2.2]
  norm_num
  constructor <;> apply or_congr <;> apply and_congr_right <;> intro _ <;>
    constructor <;> intro hlt <;> linarith only [hlt]

end
end EveryCount
#print axioms EveryCount.optima
