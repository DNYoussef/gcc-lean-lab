import PriceEvidence

/-! First learn all cheapest passers on the original bills. A final bill
may now be computed from those answers. Its winner set is requested too. -/
namespace NecessaryChecks
variable {X I : Type}
variable (price : I -> X -> Nat) (derive : (X -> Prop) -> X -> Nat)
variable (ok seen : X -> Prop)

def StableBill :=
  forall alt, (forall i x, Winner (price i) ok x <-> Winner (price i) alt x) ->
    derive alt = derive ok

-- The extra bill in a possible world is recomputed in that world.
def Joint :=
  forall alt, Agrees seen ok alt ->
    (forall i x, Winner (price i) ok x <-> Winner (price i) alt x) /\
    (forall x, Winner (derive ok) ok x <-> Winner (derive alt) alt x)

def combined (i : Option I) : X -> Nat :=
  match i with
  | none => derive ok
  | some j => price j

theorem freeze (stable : StableBill price derive ok) :
    Joint price derive ok seen <-> Knows (combined price derive ok) ok seen := by
  constructor
  . intro h alt a i x
    have yes := h alt a
    cases i with
    | some j => exact yes.1 j x
    | none =>
      have last := yes.2 x
      rw [stable alt yes.1] at last
      exact last
  . intro h alt a
    have base := fun i x => h alt a (some i) x
    refine And.intro base ?_
    rw [stable alt base]
    exact fun x => h alt a none x

theorem jointCertificate (stable : StableBill price derive ok) :
    Joint price derive ok seen <->
      forall x, (Needed price ok x \/ (forall y, ok y -> derive ok x <= derive ok y)) ->
        seen x := by
  rw [freeze price derive ok seen stable, exactCertificate]
  constructor
  . intro h x hx
    cases hx with
    | inl base =>
      cases base with
      | intro i hi => exact h x (Exists.intro (some i) hi)
    | inr last => exact h x (Exists.intro none last)
  . intro h x hx
    cases hx with
    | intro i hi =>
      cases i with
      | some j => exact h x (Or.inl (Exists.intro j hi))
      | none => exact h x (Or.inr hi)

-- Use only base bills until all base lists are identified. At that point
-- any compatible completion gives the same extra bill.
def PhaseReady (x : X) :=
  Ready price ok seen x \/
    (Knows price ok seen /\ Ready (combined price derive ok) ok seen x)

theorem phaseObservable (stable : StableBill price derive ok) {alt : X -> Prop}
    (a : Agrees seen ok alt) (x : X) (h : PhaseReady price derive ok seen x) :
    PhaseReady price derive alt seen x := by
  cases h with
  | inl r => exact Or.inl (observable price ok seen a x r)
  | inr r =>
    have keep : Knows price alt seen := by
      intro b ab i z
      have agree : Agrees seen ok b := fun y hy => (a y hy).trans (ab y hy)
      exact (r.1 alt a i z).symm.trans (r.1 b agree i z)
    have eq : combined price derive ok = combined price derive alt := by
      funext i
      cases i with
      | none => exact (stable alt (r.1 alt a)).symm
      | some _ => rfl
    refine Or.inr (And.intro keep ?_)
    rw [<- eq]
    exact observable _ ok seen a x r.2

theorem phaseStep (x : X) (h : PhaseReady price derive ok seen x) :
    Ready (combined price derive ok) ok seen x := by
  cases h with
  | inl r =>
    cases r.2 with
    | intro i hi => exact And.intro r.1 (Exists.intro (some i) hi)
  | inr r => exact r.2

theorem phaseStop (stable : StableBill price derive ok) :
    Joint price derive ok seen <-> Not (exists x, PhaseReady price derive ok seen x) := by
  rw [freeze price derive ok seen stable, stopIff]
  constructor
  . intro stop next
    cases next with
    | intro x hx => exact stop (Exists.intro x (phaseStep price derive ok seen x hx))
  . intro stop next
    have base : Knows price ok seen := by
      apply (stopIff price ok seen).mpr
      intro h
      cases h with
      | intro x hx => exact stop (Exists.intro x (Or.inl hx))
    cases next with
    | intro x hx => exact stop (Exists.intro x (Or.inr (And.intro base hx)))

-- No tie breaking assumptions. Every legal continuation finishes in time.
def Within (prior : X -> Prop) : Nat -> Prop
  | 0 => Joint price derive ok prior
  | n + 1 => Joint price derive ok prior \/
      ((exists x, PhaseReady price derive ok prior x) /\
       forall x, PhaseReady price derive ok prior x ->
         Within (fun y => prior y \/ y = x) n)

theorem phaseBudget (stable : StableBill price derive ok) (prior : X -> Prop) (xs : List X)
    (cover : Joint price derive ok (fun z => prior z \/ List.Mem z xs)) :
    Within price derive ok prior xs.length := by
  classical
  by_cases done : Joint price derive ok prior
  case pos =>
    cases xs with
    | nil => exact done
    | cons => exact Or.inl done
  case neg =>
    have possible : exists x, PhaseReady price derive ok prior x :=
      Classical.byContradiction (fun h => done ((phaseStop price derive ok prior stable).mpr h))
    let c := combined price derive ok
    have cert : Knows c ok (fun z => prior z \/ List.Mem z xs) :=
      (freeze price derive ok _ stable).mp cover
    have occurs : forall x, PhaseReady price derive ok prior x -> List.Mem x xs := by
      intro x h
      have r := phaseStep price derive ok prior x h
      exact (necessary c ok _ cert x (noWaste c ok prior x r)).resolve_left r.1
    have pos : 0 < xs.length := by
      cases possible with
      | intro x ready => exact List.length_pos_of_mem (occurs x ready)
    have len : xs.length = (xs.length - 1) + 1 := by omega
    rw [len, Within]
    refine Or.inr (And.intro possible ?_)
    intro x h
    have hx := occurs x h
    have next : Joint price derive ok (fun z => (prior z \/ z = x) \/ List.Mem z (xs.erase x)) := by
      apply (freeze price derive ok _ stable).mpr
      apply enough
      intro z hz
      by_cases eq : z = x
      . exact Or.inl (Or.inr eq)
      . cases necessary c ok _ cert z hz with
        | inl prev => exact Or.inl (Or.inl prev)
        | inr mem => exact Or.inr ((List.mem_erase_of_ne eq).mpr mem)
    rw [<- List.length_erase_of_mem hx]
    exact phaseBudget stable (fun z => prior z \/ z = x) (xs.erase x) next
termination_by xs.length
decreasing_by
  classical
  rw [List.length_erase_of_mem hx]
  omega

-- Reading the price off any winner returns the same value. Use zero if
-- the list is empty. Relative comparisons require positive denominators.
noncomputable def readCost (c : X -> Nat) (answers : X -> Prop) : Nat := by
  classical
  exact if h : exists x, answers x then c (Classical.choose h) else 0

noncomputable def leastBill (c : X -> Nat) (pass : X -> Prop) :=
  readCost c (Winner c pass)

theorem leastOfWinner (c : X -> Nat) (x : X) (w : Winner c ok x) :
    leastBill c ok = c x := by
  classical
  have ex : exists y, Winner c ok y := Exists.intro x w
  unfold leastBill readCost
  rw [dif_pos ex]
  have u := Classical.choose_spec ex
  exact Nat.le_antisymm (u.2 _ w.1) (w.2 _ u.1)

noncomputable def compromise (cost : Bool -> X -> Nat) (pass : X -> Prop) (x : X) :=
  max (cost false x * leastBill (cost true) pass)
      (cost true x * leastBill (cost false) pass)

variable (cost : Bool -> X -> Nat)

theorem compromiseStable : StableBill cost (compromise cost) ok := by
  intro alt answer
  have samePrice : forall b, leastBill (cost b) alt = leastBill (cost b) ok := by
    intro b
    unfold leastBill
    have h : Winner (cost b) ok = Winner (cost b) alt :=
      funext (fun x => propext (answer b x))
    rw [h]
  funext x
  unfold compromise
  rw [samePrice false, samePrice true]

theorem allThree :
    Joint cost (compromise cost) ok seen <->
      forall x, (Needed cost ok x \/
        (forall y, ok y -> compromise cost ok x <= compromise cost ok y)) -> seen x :=
  jointCertificate cost (compromise cost) ok seen (compromiseStable ok cost)

end NecessaryChecks

open NecessaryChecks
#print axioms freeze
#print axioms jointCertificate
#print axioms phaseObservable
#print axioms phaseStep
#print axioms phaseStop
#print axioms phaseBudget
#print axioms leastOfWinner
#print axioms compromiseStable
#print axioms allThree
