import Synergetics.PairAxis
import Synergetics.ParentRigidity
import Synergetics.PairEncoding
import Synergetics.ScalarWide
import Synergetics.TwistExact

/-!
# Joint identification under graph symmetry and first-order motion

The endpoint hypotheses can be given entirely in terms of local walk histories.
For an axial anchor there are equivalent tests using placement orbits, surviving
graph isomorphism, global totals, and the quadrance of moving sites with its
known quadratic velocity term removed. All bar conditions concern the intact
framework. No first-order rigidity of a punctured graph is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Vacancy
open FCC Coxeter
open Rigidity Rigidity.Crystal

variable {m : ℕ} {a b c d : FCC.Point}

theorem PairOrbit.cards (hm : 0 < m) (ha : Inside m a) (hb : Inside m b)
    (h : PairOrbit m a b c d) : (crystal m).PairCardsIso a b c d := by
  obtain ⟨s,e⟩ := (pair_iff_signed hm ha hb).mp h
  have inj : Function.Injective (operate s) :=
    Function.LeftInverse.injective (operate_inv s)
  have live (x : FCC.Point) :
      operate s x ∈ Graph.afterPair (crystal m).sites c d ↔
      x ∈ Graph.afterPair (crystal m).sites a b := by
    simp only [Graph.afterPair,Finset.mem_filter,mem_crystal,inside_operate]
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [inj.eq_iff]
    tauto
  refine ⟨operate s,⟨fun x => (live x).mpr,fun _ _ _ _ => @inj _ _,?_⟩,?_⟩
  · intro y hy
    exact ⟨operate s⁻¹ y,(live _).mp (by rw [operate_cancel]; exact hy),operate_cancel ..⟩
  · intro x _ y _
    change y ∈ (neighbors m x).toFinset ↔
      operate s y ∈ (neighbors m (operate s x)).toFinset
    rw [List.mem_toFinset,List.mem_toFinset,Frame.adjacent_iff,Frame.adjacent_iff,
      inside_operate,Frame.quadrance_operate]

/-- First-order rigid motion on the bars forces the first-order condition
on every pair, even when their graph distance is large. -/
theorem all_pairs_rate (hm : 0 < m) (ha : Inside m a) (hb : Inside m b)
    {u : Velocity} (hu : Flex m u) : dot3 (pos a - pos b) (u a - u b) = 0 := by
  obtain ⟨w,e,_⟩ := (infinitesimal_rigidity hm u).mp hu
  rw [e _ ha,e _ hb]
  let p : Pose 2 3 := ![pos a,pos b]
  let bars : Bars 2 1 := fun _ => (0,1)
  have h := space_motion_preserves p bars (show spaceMotion p w ∈
    LinearMap.range (spaceMotion p) from ⟨_,rfl⟩)
  have z := congrFun (LinearMap.mem_ker.mp h) 0
  rw [rate_dot3] at z
  exact z

/-- Squared distance along a straight velocity extrapolation after
subtracting the exact second-order term. -/
def corrected (u : Velocity) (t : ℝ) (a b : FCC.Point) : ℝ :=
  RationalTrig.quadrance (pos a + t • u a) (pos b + t • u b) -
    t^2 * RationalTrig.quadrance (u a) (u b)

theorem corrected_eq (hm : 0 < m) (ha : Inside m a) (hb : Inside m b)
    {u : Velocity} (hu : Flex m u) (t : ℝ) :
    corrected u t a b = (Frame.quadrance a b : ℝ) := by
  rw [← raw_quadrance]
  calc
    _ = RationalTrig.quadrance (pos a) (pos b) +
        2*t*dot3 (pos a - pos b) (u a - u b) := by
      simp only [corrected,RationalTrig.quadrance,RationalTrig.q,dotProduct,
        Fin.sum_univ_three,dot3,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    _ = _ := by rw [all_pairs_rate hm ha hb hu];ring

theorem axial_identification (hm : 0 < m) (ha : Inside m a) (hb : Inside m b)
    (hc : Inside m c) (hd : Inside m d) (ab : a ≠ b) (cd : c ≠ d)
    (axis : Wave.Axial a)
    (ac : ∀ i ≤ depth m, walks m i a = walks m i c)
    (bd : ∀ i ≤ depth m, walks m i b = walks m i d)
    {u v : Velocity} (hu : Flex m u) (hv : Flex m v) (t : ℝ) :
    (PairOrbit m a b c d ↔ corrected u t a b = corrected v t c d) ∧
    (PairOrbit m a b c d ↔ ∀ i ≤ 4*m, deletedPair m a b i = deletedPair m c d i) ∧
    (PairOrbit m a b c d ↔ (crystal m).PairCardsIso a b c d) := by
  have k : Wave.Matched a b c d := .inl
    ⟨(history_iff_key hm ha hc).mp ac,(history_iff_key hm hb hd).mp bd⟩
  obtain ⟨geometric,graph⟩ := Wave.axial_detection hm ha hb hc hd ab cd axis k
  rw [corrected_eq hm ha hb hu,corrected_eq hm hc hd hv,Int.cast_inj]
  exact ⟨geometric,graph,fun o => o.cards hm ha hb,
    fun iso => graph.mpr fun i _ => (crystal m).pair_card_totals iso i⟩

/-- The obstruction survives even arbitrary first-order rigid motions
and exact rational data for the stationary endpoints. -/
theorem twist_obstruction {r s : ℕ} (e : Twist.Valid m r s)
    {u v : Velocity} (hu : Flex m u) (hv : Flex m v) (t : ℝ) :
    let p := Twist.start m r
    let q := Twist.target m r
    let w := Twist.other m r
    (∀ i, walks m i q = walks m i w) ∧
    corrected u t p q = corrected v t p w ∧
    RationalTrig.spread (Twist.vec p) (Twist.vec q) =
      RationalTrig.spread (Twist.vec p) (Twist.vec w) ∧
    (∀ i < Twist.first m, deletedPair m p q i = deletedPair m p w i) ∧
    deletedPair m p q (Twist.first m) < deletedPair m p w (Twist.first m) ∧
    ¬ (crystal m).PairCardsIso p q p w := by
  obtain ⟨hp,hq,hw,_⟩ := Twist.sites e
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 7) e.1
  refine ⟨fun i => orbit_invariant m i (Twist.same_key ..),?_,(Twist.same_metric ..).2,
    fun _ hi => Twist.deleted_before e hi,Twist.deleted_split e,Twist.different_cards e⟩
  rw [corrected_eq hm hp hq hu,corrected_eq hm hp hw hv,Wave.quarter_equal_quadrance]

end Synergetics.Vacancy
end
