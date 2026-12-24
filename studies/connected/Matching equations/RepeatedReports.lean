import CrossMath.Maslov
import CrossMath.Sharing
import GKRelatives.Maslov

/- Exact copies with known class labels. No independence assumption. -/
namespace RepeatedReports
open Finset Real CrossMath.Maslov GK.Maslov

theorem binary : soft = plus := rfl

theorem finite {A : Type} (s : Finset A) (x : A -> Real) (h : Real) :
    finiteSoft s x h = smoothMax h s x := rfl

theorem repeated {h : Real} (hh : 0 < h) (n : Nat) (hn : 0 < n) (x : Real) :
    finiteSoft univ (fun _ : Fin n => x) h = x + h * log n := by
  have pos : (0 : Real) < n := by exact_mod_cast hn
  rw [finiteSoft, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      log_mul pos.ne' (exp_pos _).ne', log_exp, mul_add]
  have cancel : h * (x/h) = x := by field_simp
  rw [cancel, add_comm]

theorem wins {h : Real} (hh : 0 < h) (n : Nat) (hn : 0 < n) (x y : Real) :
    y < smoothMax h univ (fun _ : Fin n => x) <-> y - x < h * log n := by
  rw [<- finite, repeated hh n hn]
  constructor <;> intro bound <;> linarith

theorem corrected {h : Real} (hh : 0 < h) (n : Nat) (hn : 0 < n) (x : Real) :
    smoothMax h univ (fun _ : Fin n => x - h * log n) = x := by
  rw [<- finite, repeated hh n hn, sub_add_cancel]

/-- Dividing each exponential contribution by its number of copies
    is precisely the sharing rule, even for different class sizes. -/
theorem pooled {A B : Type} (s : Finset A) (copies : A -> Finset B)
    (hc : forall i, Membership.mem s i -> (copies i).Nonempty)
    (x : A -> Real) {h : Real} (hh : 0 < h) :
    finiteSoft (@Finset.sigma A (fun _ => B) s copies)
      (fun p => x p.1 - h * log (copies p.1).card) h = smoothMax h s x := by
  unfold finiteSoft smoothMax
  apply congrArg (fun t => h * log t)
  rw [<- CrossMath.Sharing.conserve s copies hc (fun i => exp (x i / h))]
  apply sum_congr rfl
  intro p hp
  have pos : (0 : Real) < (copies p.1).card := by
    exact_mod_cast card_pos.mpr (hc p.1 (mem_sigma.mp hp).1)
  have cancel : h * log (copies p.1).card / h = log (copies p.1).card := by field_simp
  rw [sub_div, cancel, exp_sub, exp_log pos]

end RepeatedReports

#print axioms RepeatedReports.binary
#print axioms RepeatedReports.finite
#print axioms RepeatedReports.repeated
#print axioms RepeatedReports.wins
#print axioms RepeatedReports.corrected
#print axioms RepeatedReports.pooled
