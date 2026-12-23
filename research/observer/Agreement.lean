import Reference
import Resolution

/-! Agreement versus pooling. One record per source identity. Both
observers use the same erasure mask. The two proposed explanations
can attribute wrong entries to different slots. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Agreement
open Finset Observer.Arrivals Observer.Records Observer.Frames
open QuantumInfo QuantumInfo.Reference
variable {I : Type} [DecidableEq I]

/-- Could the first observer fit x and the second fit z on one common
record? This does not presume a global fit to either candidate. -/
def splitFit (a b : Finset I) (x z err : I -> Real) (e t : Nat) : Prop :=
  exists E B C : Finset I, E.card <= e /\ B.card <= t /\ C.card <= t /\
    exists y : I -> Real, fits a E B x y err /\ fits b E C z y err

theorem overlap (a b : Finset I) (x z err : I -> Real) (e t : Nat)
    (he : forall i, 0 <= err i) :
    splitFit a b x z err e t <-> ambiguous (Inter.inter a b) x z err e t := by
  constructor
  . intro h
    cases h
    rename_i E h
    cases h
    rename_i B h
    cases h
    rename_i C h
    cases h.2.2.2
    rename_i y hy
    exact Exists.intro E (Exists.intro B (Exists.intro C (And.intro h.1
      (And.intro h.2.1 (And.intro h.2.2.1 (Exists.intro y (And.intro
        (fun i hi => hy.1 i (mem_inter.mp hi).1)
        (fun i hi => hy.2 i (mem_inter.mp hi).2))))))))
  intro h
  cases h
  rename_i E h
  cases h
  rename_i B h
  cases h
  rename_i C h
  cases h.2.2.2
  rename_i y hy
  let r := fun i => if Membership.mem a i then
      (if Membership.mem b i then y i else x i) else z i
  refine Exists.intro E (Exists.intro B (Exists.intro C (And.intro h.1
    (And.intro h.2.1 (And.intro h.2.2.1 (Exists.intro r (And.intro ?_ ?_)))))))
  . intro i hi ei bi
    dsimp only [r]
    rw [if_pos hi]
    split
    . exact hy.1 i (mem_inter.mpr (And.intro hi (by assumption))) ei bi
    . rw [sub_self, abs_zero]; exact he i
  . intro i hi ei ci
    dsimp only [r]
    rw [if_pos hi]
    split
    . exact hy.2 i (mem_inter.mpr (And.intro (by assumption) hi)) ei ci
    . rw [sub_self, abs_zero]; exact he i

theorem agreement_iff (a b : Finset I) (x z err : I -> Real) (e t : Nat)
    (he : forall i, 0 <= err i) :
    Not (splitFit a b x z err e t) <->
    e + 2*t < (separated (Inter.inter a b) x z err).card := by
  rw [overlap a b x z err e t he, threshold _ _ _ _ _ _ he, not_le]

/-- Pooling counts shared source identities only once. -/
theorem pooled_iff (a b : Finset I) (x z err : I -> Real) (e t : Nat)
    (he : forall i, 0 <= err i) :
    Not (ambiguous (Union.union a b) x z err e t) <->
      e + 2*t + (separated (Inter.inter a b) x z err).card <
        (separated a x z err).card + (separated b x z err).card := by
  rw [threshold _ _ _ _ _ _ he, not_le]
  have both := card_union_add_card_inter (separated a x z err) (separated b x z err)
  have w : separated (Inter.inter a b) x z err =
      Inter.inter (separated a x z err) (separated b x z err) := by
    ext i
    simp only [separated, mem_filter, mem_inter]
    tauto
  rw [w, <- both, add_lt_add_iff_right]
  unfold separated
  rw [filter_union]

/-- When both observers can forward records to a later event, successful
pooling still succeeds there under the same budget and ideal retention. -/
theorem later {V : Type} [NormedAddCommGroup V] [InnerProductSpace Real V]
    [Fintype I] (src : I -> Prod Real V) {a b c : Prod Real V}
    (ha : reaches a c) (hb : reaches b c) (x z err : I -> Real) (e t : Nat)
    (he : forall i, 0 <= err i)
    (h : Not (ambiguous (Union.union (available src a) (available src b)) x z err e t)) :
    Not (ambiguous (available src c) x z err e t) := by
  classical
  rw [threshold _ _ _ _ _ _ he, not_le] at h
  rw [threshold _ _ _ _ _ _ he, not_le]
  apply lt_of_lt_of_le h
  apply card_le_card
  intro i hi
  have h' := mem_filter.mp hi
  apply mem_filter.mpr
  refine And.intro (mem_filter.mpr (And.intro (mem_univ i) ?_)) h'.2
  rcases mem_union.mp h'.1 with left | right
  . exact causal_trans (mem_filter.mp left).2 ha
  . exact causal_trans (mem_filter.mp right).2 hb

/-- Only references sensitive enough at the proposed contrast gap
can prevent the two observers fitting opposing states. -/
theorem shared_reference (a b : Finset I) (R S : PairOp) (C : I -> PairOp)
    (err : I -> Real) (e t : Nat) (he : forall i, 0 <= err i) :
    Not (splitFit a b (fun i => signal R (C i) K K)
      (fun i => signal S (C i) K K) err e t) <->
    e + 2*t < Resolution.count (Inter.inter a b) err (fun i => contrast (C i))
      (contrast R - contrast S) := by
  rw [overlap _ _ _ _ _ _ _ he]
  apply Resolution.resolution _ _ _ _ _ _ he e t
  intro i
  dsimp only
  rw [factor, factor, sub_mul]

/-- Each site has two decisive slots and one is shared. One arbitrary
error defeats either site alone. Pooling gives three distinct slots. -/
theorem pooled_example :
    let a : Finset Nat := {0,1}
    let b : Finset Nat := {1,2}
    let x : Nat -> Real := fun _ => 0
    let z : Nat -> Real := fun _ => 1
    ambiguous a x z x 0 1 /\ ambiguous b x z x 0 1 /\
    splitFit a b x z x 0 1 /\ Not (ambiguous (Union.union a b) x z x 0 1) := by
  intro a b x z
  have ok : forall i, 0 <= x i := fun _ => le_rfl
  rw [overlap _ _ _ _ _ _ _ ok]
  simp only [threshold _ x z x 0 1 ok]
  norm_num [separated, x, z, a, b]

end Observer.Agreement
