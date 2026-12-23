import PhysicalRecovery
import Mathlib.Algebra.Order.Floor.Semiring

/-! A fixed-length minimax error for a scalar ambiguity. The sender
knows the true scalar exactly, the receiver has a possibly ambiguous
record, and the supplementary message is noiseless. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Recovery
open Fuller.Belief

variable {W R : Type}

/-- Send one of 2^k packets, allowing the encoder to see the record. -/
def Approx (can : W -> R -> Prop) (value : W -> Real) (k : Nat) (eps : Real) :=
  Exists fun send : R -> W -> Packet k => Exists fun read : R -> Packet k -> Real =>
    forall w r, can w r -> abs (value w - read r (send r w)) <= eps

/-- A full interval of answers at one record forces a sharp error floor.
The matching construction does not even need the record at the encoder. -/
theorem unit_cost (can : W -> R -> Prop) (value : W -> Real)
    (bounded : forall w r, can w r -> 0 <= value w /\ value w <= 1)
    (r : R) (full : forall p : Real, 0 <= p -> p <= 1 ->
      Exists fun w => can w r /\ value w = p)
    (k : Nat) (eps : Real) :
    Approx can value k eps <-> 1 <= 2 * (2^k : Real) * eps := by
  let n : Nat := 2^k
  have hn : 0 < n := by unfold n; positivity
  have pos : 0 < (n : Real) := by exact_mod_cast hn
  have cast : (n : Real) = 2^k := by simp [n]
  rw [<- cast]
  constructor
  . intro h
    cases h; rename_i send ht
    cases ht; rename_i read ok
    by_contra! small
    have point (i : Fin (n+1)) :
        Exists fun w => can w r /\ value w = (i.val : Real)/n := by
      apply full
      . positivity
      . apply (div_le_one pos).mpr
        exact_mod_cast Nat.le_of_lt_succ i.isLt
    let w (i : Fin (n+1)) := Classical.choose (point i)
    let code (i : Fin (n+1)) := send r (w i)
    have close (i : Fin (n+1)) :
        -(eps*n) <= (i.val : Real) - read r (code i) * n /\
        (i.val : Real) - read r (code i) * n <= eps*n := by
      have t : can (w i) r /\ value (w i) = (i.val : Real)/n :=
        Classical.choose_spec (point i)
      have a := abs_le.mp (ok (w i) r t.1)
      rw [t.2] at a
      have l := mul_le_mul_of_nonneg_right a.1 pos.le
      have u := mul_le_mul_of_nonneg_right a.2 pos.le
      have d : (i.val : Real)/n*n = i.val := by field_simp
      unfold code
      constructor <;> linarith only [l,u,d]
    have order (i j : Fin (n+1)) (eq : code i = code j) : i.val <= j.val := by
      by_contra! gt
      have step : (j.val : Real)+1 <= i.val := by exact_mod_cast gt
      have a := close i
      rw [eq] at a
      linarith only [a.2, (close j).1, step, small]
    have inj : Function.Injective code := by
      intro i j eq
      exact Fin.ext (le_antisymm (order i j eq) (order j i eq.symm))
    have bad := Fintype.card_le_of_injective code inj
    simp [Packet,n] at bad
  intro bound
  letI : NeZero n := {out := Nat.ne_of_gt hn}
  have encode : Enough (Fin n) k := (capacity _ _).mpr (by simp [n])
  cases encode; rename_i send ht
  cases ht; rename_i read inv
  let slot (v : Real) : Fin n :=
    Fin.mk (min (Nat.floor (v*n)) (n-1)) (by omega)
  refine Exists.intro (fun _ w => send (slot (value w))) (Exists.intro
    (fun _ m => (((read m).val : Real) + 1/2)/n) ?_)
  intro w s hw
  simp only [inv (slot (value w))]
  have b := bounded w s hw
  have cell : ((slot (value w)).val : Real) <= value w*n /\
      value w*n <= ((slot (value w)).val : Real)+1 := by
    have nonneg := mul_nonneg b.1 pos.le
    unfold slot
    by_cases h : Nat.floor (value w*n) <= n-1
    . simp only [min_eq_left h]
      exact And.intro (Nat.floor_le nonneg) (Nat.lt_floor_add_one _).le
    simp only [min_eq_right (le_of_not_ge h)]
    have l : ((n-1 : Nat) : Real) <= Nat.floor (value w*n) := by
      exact_mod_cast le_of_not_ge h
    have a : ((n-1 : Nat) : Real) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    exact And.intro (le_trans l (Nat.floor_le nonneg))
      (by rw [a]; exact mul_le_of_le_one_left pos.le b.2)
  have d : (((slot (value w)).val : Real)+1/2)/n*n =
      ((slot (value w)).val : Real)+1/2 := by field_simp
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_right _ pos <;> linarith only [d,cell.1,cell.2,bound]

open QuantumInfo Matrix

/-- All mixtures have the same local product data. The target here
is the joint expectation, not a norm error on arbitrary matrices. -/
theorem mixture_cost (k : Nat) (eps : Real) :
    Approx (fun p r => 0 <= p /\ p <= 1 /\ products (mixture p) r)
      (fun p => trace (mixture p * effect true)) k eps <->
      1 <= 2 * (2^k : Real) * eps := by
  apply unit_cost _ _ _ (QuantumInfo.Pair.data (rho true))
  . intro p lo hi
    have a := hidden p lo hi
    exact Exists.intro p (And.intro (And.intro lo (And.intro hi a.1)) a.2)
  intro p r h
  rw [(hidden p h.1 h.2.1).2]
  exact And.intro h.1 h.2.1

open Observer.Gravity

/-- If an external prior restricts the constant to the unit interval,
every value in it can share one null record by the shift theorem. -/
theorem gravity_cost {P : Type} {R T : P -> SymForm} {c L : Real}
    (base : Solves R T c L) (k : Nat) (eps : Real) :
    Approx (fun w r => light T c w r /\ 0 <= w.2 /\ w.2 <= 1)
      Prod.snd k eps <-> 1 <= 2 * (2^k : Real) * eps := by
  apply unit_cost _ _ (fun _ _ h => h.2) (field R)
  intro p lo hi
  have ex : Exists fun S => Solves S T c p := by
    simpa using shifted_solution base (p-L)
  cases ex; rename_i S sol
  refine Exists.intro (S,p) (And.intro (And.intro
    (And.intro sol ?_) (And.intro lo hi)) rfl)
  intro i t x y z hn
  have a := transfer sol base i t x y z
  rw [hn,mul_zero] at a
  exact sub_eq_zero.mp a

end Observer.Recovery
