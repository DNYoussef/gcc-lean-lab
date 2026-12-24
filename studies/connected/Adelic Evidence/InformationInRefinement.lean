import Synergetics.WalkLattice
import Synergetics.WalkRefinement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace InformationInRefinement
open Finset
open scoped Classical
noncomputable section

variable {X A B : Type} (s : Finset X) (p : X -> Real) (S : X -> A) (T : X -> B)

/-- With positive weights summing to one, this is Shannon H(T | S) in nats.
Each site contributes its probability times the negative log of the conditional
probability of its key given its observation. Scaling all weights scales the sum. -/
def residue : Real :=
  s.sum fun x =>
    let c := s.filter fun y => S x = S y
    p x * Real.log (c.sum p / (c.filter fun y => T x = T y).sum p)

theorem residue_spec (hp : forall x, Membership.mem s x -> 0 < p x) :
    And (0 <= residue s p S T) (residue s p S T = 0 <->
    forall x y, Membership.mem s x -> Membership.mem s y -> S x = S y -> T x = T y) := by
  let c := fun x => s.filter fun y => S x = S y
  let j := fun x => (c x).filter fun y => T x = T y
  have pos (x) (hx : Membership.mem s x) : 0 < (j x).sum p := by
    apply sum_pos (fun y hy => hp y (mem_filter.mp (mem_filter.mp hy).1).1)
    exact Exists.intro x (mem_filter.mpr (And.intro (mem_filter.mpr (And.intro hx rfl)) rfl))
  have bound (x y) (hy : Membership.mem (c x) y) :
      (if T x = T y then p y else 0) <= p y := by
    split
    exact le_rfl
    exact (hp y (mem_filter.mp hy).1).le
  have nonneg : forall z, Membership.mem s z ->
      0 <= p z * Real.log ((c z).sum p / (j z).sum p) := by
    intro z hz
    apply mul_nonneg (hp z hz).le
    apply Real.log_nonneg
    apply (one_le_div (pos z hz)).mpr
    unfold j
    rw [sum_filter]
    exact sum_le_sum (bound z)
  refine And.intro (sum_nonneg nonneg) ?_
  change s.sum (fun x => p x * Real.log ((c x).sum p / (j x).sum p)) = 0 <-> _
  constructor
  case mp =>
    intro h x y hx hy e
    by_contra ne
    have lt : (j x).sum p < (c x).sum p := by
      unfold j
      rw [sum_filter]
      apply sum_lt_sum (bound x)
      exact Exists.intro y (And.intro (mem_filter.mpr (And.intro hy e)) (by
        rw [if_neg ne]
        exact hp y hy))
    exact (mul_pos (hp x hx) (Real.log_pos ((one_lt_div (pos x hx)).mpr lt))).ne'
      ((sum_eq_zero_iff_of_nonneg nonneg).mp h x hx)
  case mpr =>
    intro determines
    apply sum_eq_zero
    intro x hx
    have eq : j x = c x := by
      apply filter_true_of_mem
      intro y hy
      exact determines x y hx (mem_filter.mp hy).1 (mem_filter.mp hy).2
    rw [<- eq, div_self (pos x hx).ne', Real.log_one, mul_zero]

open Synergetics.FCC Synergetics.FCC.Refinement

theorem orbit_threshold {m : Nat} (hm : 0 < m) (t : Nat)
    (sites : Finset Point) (law : Point -> Real)
    (cover : forall x, Membership.mem sites x <-> Inside m x)
    (positive : forall x, Membership.mem sites x -> 0 < law x) :
    residue sites law (paint m t) key = 0 <-> depth m <= t := by
  rw [(residue_spec _ _ _ _ positive).2, <- sharp hm t]
  constructor
  case mp =>
    intro h x y hx hy
    exact Iff.intro (fun e => (orbit_iff_key_all hm hx hy).mpr
      (h x y ((cover x).mpr hx) ((cover y).mpr hy) e)) (fun o => invariant hx o t)
  case mpr =>
    intro h x y hx hy e
    have a := (cover x).mp hx
    have b := (cover y).mp hy
    exact (orbit_iff_key_all hm a b).mp ((h x y a b).mp e)

def sites (m : Nat) := (nodes m).toFinset
def uniform (m : Nat) (_ : Point) : Real := 1 / (sites m).card

theorem covers (m : Nat) (x : Point) : Membership.mem (sites m) x <-> Inside m x :=
  List.mem_toFinset.trans (nodes_mem m x)

theorem card_pos_real (m : Nat) : 0 < ((sites m).card : Real) := by
  have h : (sites m).Nonempty := by
    refine Exists.intro ((m : Int), 0, 0) ((covers m _).mpr ?_)
    simp [Inside, peak, mass]
    omega
  exact Nat.cast_pos.mpr (card_pos.mpr h)

theorem uniform_total (m : Nat) : (sites m).sum (uniform m) = 1 := by
  unfold uniform
  rw [sum_const, nsmul_eq_mul, mul_one_div, div_self (card_pos_real m).ne']

theorem uniform_threshold {m : Nat} (hm : 0 < m) (t : Nat) :
    let H := residue (sites m) (uniform m) (paint m t) key
    And (0 < H <-> t < depth m) (H = 0 <-> depth m <= t) := by
  have hp : forall x, Membership.mem (sites m) x -> 0 < uniform m x :=
    fun _ _ => div_pos one_pos (card_pos_real m)
  have h := orbit_threshold hm t _ _ (covers m) hp
  have hn := (residue_spec _ _ (paint m t) key hp).1
  refine And.intro ?_ h
  exact (lt_iff_le_and_ne.trans (and_iff_right hn)).trans
    (ne_comm.trans ((not_congr h).trans not_le))

end
end InformationInRefinement

#print axioms InformationInRefinement.residue_spec
#print axioms InformationInRefinement.orbit_threshold
#print axioms InformationInRefinement.uniform_total
#print axioms InformationInRefinement.uniform_threshold
