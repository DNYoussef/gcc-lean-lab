import Frontier.Retry
import Frontier.Survival
import Frontier.Reserve
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
noncomputable section

namespace Manuscript
open Finset

-- Paper 1. A service must honor both switch commands. Failed tests
-- are detectable without irreversible effects and consume one attempt.
def faithful {P : Type} (response : P -> Bool -> Bool) (p : P) :=
  response p false = false /\ response p true = true

theorem effectiveExit {P : Type} [DecidableEq P] {n : Nat}
    (schedule : Fin n -> P) (response : P -> Bool -> Bool) (k : Nat) :
    let usable := (univ.image schedule).filter
      (fun p => response p false = false /\ response p true = true)
    (forall down : Finset P, down.card <= k -> exists i,
      faithful response (schedule i) /\ Not (Membership.mem down (schedule i))) <->
      k < usable.card := by
  intro usable
  constructor
  . intro h
    apply lt_of_not_ge
    intro small
    cases h usable small
    rename_i i hi
    exact hi.2 (mem_filter.mpr (And.intro
      (mem_image.mpr (Exists.intro i (And.intro (mem_univ i) rfl))) hi.1))
  . intro h down small
    by_contra! no
    have sub : forall p, Membership.mem usable p -> Membership.mem down p := by
      intro p hp
      have parts := mem_filter.mp hp
      cases mem_image.mp parts.1
      rename_i i hi
      rw [<- hi.2]
      apply no
      rw [hi.2]
      exact parts.2
    exact (not_le_of_gt h) ((card_le_card (fun {p} a => sub p a)).trans small)

-- Paper 2. A failure is witnessed by one compatible world per action.
-- The worlds need not be distinct. No finiteness assumption on reports.
open Frontier.Survival

theorem obstruction {W R A : Type} (see : W -> R -> Prop) (ok : W -> A -> Prop) :
    Not (Safe see ok) <-> exists r, exists witness : A -> W,
      forall a, see (witness a) r /\ Not (ok (witness a) a) := by
  classical
  rw [common]
  constructor
  . intro bad
    push_neg at bad
    cases bad; rename_i r hr
    exact Exists.intro r (Exists.intro (fun a => Classical.choose (hr a))
      (fun a => Classical.choose_spec (hr a)))
  . intro bad rule
    cases bad; rename_i r hr
    cases hr; rename_i f hf
    cases rule r; rename_i a ha
    exact (hf a).2 (ha _ (hf a).1)

-- For every nonempty finite menu its full size may be required.
theorem sharp {A : Type} [Nonempty A] :
    Not (Safe (fun (_ : A) (_ : Unit) => True) (fun w a => Ne w a)) /\
    forall omitted : A, Safe (fun w (_ : Unit) => Ne w omitted) (fun w a => Ne w a) := by
  constructor
  . apply (obstruction _ _).mpr
    exact Exists.intro () (Exists.intro id (fun _ => And.intro trivial (fun h => h rfl)))
  . intro omitted
    exact Exists.intro (fun _ => omitted) (fun _ _ h => h)

-- Paper 3. Refunds on failure, full payments on success. The value
-- is the incremental value of a funded project over the fallback.
variable {I : Type} [Fintype I]

def total (c : I -> Real) := Finset.sum univ c

def reward (target value aggregate own : Real) :=
  if target <= aggregate then value - own else 0

def nash (target : Real) (v c : I -> Real) :=
  (forall i, 0 <= c i) /\ forall i b, 0 <= b ->
    reward target (v i) (total c - c i + b) b <= reward target (v i) (total c) (c i)

theorem funded (K : Real) (v c : I -> Real) (positive : 0 < K) (hv : forall i, 0 <= v i) :
    K <= total c /\ nash K v c <->
    total c = K /\ forall i, 0 <= c i /\ c i <= v i := by
  constructor
  . intro h
    have exactK : total c = K := by
      apply le_antisymm _ h.1
      by_contra! over
      have somePay : exists i, 0 < c i := by
        by_contra! zero
        have z : total c <= 0 := Finset.sum_nonpos (fun i _ => zero i)
        linarith
      cases somePay; rename_i i ci
      let cut := min (c i) (total c - K)
      have cp : 0 < cut := lt_min ci (sub_pos.mpr over)
      have one : cut <= c i := min_le_left _ _
      have two : cut <= total c - K := min_le_right _ _
      have test := h.2.2 i (c i - cut) (by linarith)
      rw [reward, if_pos (by linarith), reward, if_pos h.1] at test
      linarith
    refine And.intro exactK ?_
    intro i
    refine And.intro (h.2.1 i) ?_
    have z := h.2.2 i 0 le_rfl
    rw [reward, reward, if_pos h.1] at z
    split at z
    . rename_i enough
      have ne := h.2.1 i
      have null : c i = 0 := by linarith
      exact le_trans null.le (hv i)
    . linarith
  . intro h
    refine And.intro h.1.ge (And.intro (fun i => (h.2 i).1) ?_)
    intro i b _
    rw [reward, reward, if_pos h.1.ge]
    split
    . rename_i pay; linarith [h.1]
    . linarith [(h.2 i).2]

theorem voluntary (K : Real) (v : I -> Real) (positive : 0 < K)
    (hv : forall i, 0 <= v i) :
    (exists c, K <= total c /\ nash K v c) <-> K <= total v := by
  constructor
  . intro h
    cases h; rename_i c hc
    have cert := (funded K v c positive hv).mp hc
    rw [<- cert.1]
    exact Finset.sum_le_sum (fun i _ => (cert.2 i).2)
  . intro bound
    have pos := lt_of_lt_of_le positive bound
    let share := K / total v
    have lo : 0 <= share := div_nonneg positive.le pos.le
    have hi : share <= 1 := (div_le_one pos).mpr bound
    refine Exists.intro (fun i => share * v i) ((funded _ _ _ positive hv).mpr ?_)
    constructor
    . change Finset.sum univ (fun i => share * v i) = K
      rw [<- Finset.mul_sum]
      change K / total v * total v = K
      field_simp
    . intro i
      exact And.intro (mul_nonneg lo (hv i)) (by nlinarith [hv i])

theorem noPledges (K : Real) (v : I -> Real) (positive : 0 < K) :
    nash K v (fun _ => 0) <-> forall i, v i <= K := by
  have z : total (fun _ : I => 0) = 0 := by simp [total]
  unfold nash
  simp only [z, sub_zero, zero_add, reward, if_neg (not_le_of_gt positive)]
  constructor
  . intro h i
    have r := h.2 i K positive.le
    rw [if_pos le_rfl] at r
    linarith
  . intro h
    refine And.intro (fun _ => le_rfl) ?_
    intro i b _
    split
    . rename_i enough; linarith [h i]
    . exact le_rfl

theorem financedPath (years : List Frontier.Reserve.Year) (v : I -> Real)
    (positive : 0 < Frontier.Reserve.capital years) (hv : forall i, 0 <= v i) :
    (exists c, Frontier.Reserve.feasible years (total c) /\
      nash (Frontier.Reserve.capital years) v c) <->
    Frontier.Reserve.capital years <= total v := by
  simp only [Frontier.Reserve.exactCapital]
  exact voluntary _ _ positive hv

end Manuscript
