import Mathlib.Data.Nat.Choose.Basic

/-! Scarf et al. (2012), Figure 1. Finite arithmetic only. Independence,
fair null, group membership and coding come from outside the proof. -/
set_option autoImplicit false
namespace Observer.ChoiceAudit

/-- Count fair binary sequences at least as extreme in one direction. -/
def upper (n k : Nat) :=
  (((List.range (n+1)).filter (fun i => decide (k <= i))).map (Nat.choose n)).sum

theorem one_choice :
    20 * upper 16 12 < 2^16 /\ 20 * upper 16 11 >= 2^16 /\
    20 * upper 15 11 >= 2^15 /\ 20 * upper 17 12 >= 2^17 /\
    20 * upper 8 7 < 2^8 /\ 20 * upper 8 6 >= 2^8 := by
  decide +kernel

/-- For two groups of 16, condition on the total choosing helper. Sum
table multiplicities no larger than the observed one, including ties. -/
def significant (a b : Nat) : Bool :=
  let mass := fun i => Nat.choose 16 i * Nat.choose 16 (a+b-i)
  let all := ((List.range 17).filter (fun i => decide (i <= a+b))).map mass
  decide (20 * (all.filter (fun w => decide (w <= mass a))).sum < all.sum)

/-- The direct comparison survives each possible single switch. Two
switches in the top group give a counterexample to further robustness. -/
theorem two_choices :
    significant 12 4 = true /\ significant 11 4 = true /\ significant 13 4 = true /\
    significant 12 3 = true /\ significant 12 5 = true /\ significant 10 4 = false := by
  decide +kernel

end Observer.ChoiceAudit
