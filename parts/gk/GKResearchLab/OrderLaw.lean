import GKResearchLab.GapVolume
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sorting a row of uniform observations

Off the null set of ties, each row has just one permutation that puts it in order.
The corresponding regions have equal volume. This gives the factorial density on
the ordered unit simplex in `order_volume`. In the separate measurability argument
the regions may overlap, because only their union matters.

Compare A. DasGupta, Finite Sample Theory of Order Statistics and Extremes,
Theorem 6.1 and Example 6.2, PDF pp. 2-3,
https://www.stat.purdue.edu/~dasgupta/orderstats.pdf
That density uses strict order. Including ties leaves all integrals unchanged.
-/

open MeasureTheory MeasureTheory.Measure Set

noncomputable section
namespace GapVolume
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A row of n real coordinates. -/
abbrev Row (n : Nat) := Fin n -> Real
/-- A reordering of the n coordinate labels. -/
abbrev Perm (n : Nat) := Equiv.Perm (Fin n)
variable {n : Nat}

/-- Sort the values into nondecreasing order, retaining multiplicities. -/
def sorted (x : Row n) : Row n := Function.comp x (Tuple.sort x)
/-- The closed unit cube of rows. -/
def cube (n : Nat) : Set (Row n) := {x | forall i, And (0 <= x i) (x i <= 1)}

/-- Order is a finite family of measurable coordinate comparisons. -/
lemma meas_mono : MeasurableSet {x : Row n | Monotone x} := by
  change MeasurableSet {x : Row n | forall i j, i <= j -> x i <= x j}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

/-- The cube is measurable even for the empty row. -/
lemma meas_cube : MeasurableSet (cube n) := by
  unfold cube
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)

/-- Distinct entries can be tested by measurable pairwise comparisons. -/
lemma meas_injective : MeasurableSet {x : Row n | Function.Injective x} := by
  have e : {x : Row n | Function.Injective x} =
      {x : Row n | forall i j, Not (i = j) -> Not (x i = x j)} := by
    ext x
    exact Iff.intro (fun h _ _ hne he => hne (h he)) (fun h i j he => by
      by_contra hne
      exact h i j hne he)
  rw [e]
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (measurableSet_eq_fun (measurable_pi_apply i)
      (measurable_pi_apply j)).compl

/-- A tie at two distinct labels lies in a proper linear subspace of zero volume. -/
lemma no_ties : volume {x : Row n | Not (Function.Injective x)} = 0 := by
  rw [<- ae_iff]
  have h : Filter.Eventually (fun x : Row n => forall i j, Not (i = j) ->
      Not (x i = x j)) (ae volume) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hne => ?_
    let f : LinearMap (RingHom.id Real) (Row n) Real := @LinearMap.proj Real (Fin n) _ (fun _ => Real) _ _ i - @LinearMap.proj Real (Fin n) _ (fun _ => Real) _ _ j
    have proper : Not (LinearMap.ker f = (Top.top)) := by
      intro eq
      have aux : Membership.mem (LinearMap.ker f) (fun k => (k.val : Real)) := by simp [eq]
      have he := LinearMap.mem_ker.mp aux
      simp [f, sub_eq_zero] at he
      exact hne (Fin.ext he)
    rw [ae_iff]
    have e : {x : Row n | Not (Not (x i = x j))} =
        (LinearMap.ker f : Set (Row n)) := by
      ext x
      simp [f, sub_eq_zero]
    rw [e]
    exact addHaar_submodule volume (LinearMap.ker f) proper
  exact h.mono fun x hx i j he => by by_contra hne; exact hx i j hne he

/-- Relabeling coordinates preserves Lebesgue measure. -/
lemma perm_measure (p : Perm n) : MeasurePreserving
    (fun x : Row n => Function.comp x p) volume volume := by
  have e : (fun x : Row n => Function.comp x p) =
      (MeasurableEquiv.piCongrLeft (fun _ => Real) p.symm : Row n -> Row n) := by
    funext x i
    rw [MeasurableEquiv.coe_piCongrLeft]
    simpa using (Equiv.piCongrLeft_apply_apply (fun _ => Real) p.symm x (p i)).symm
  rw [e]
  exact volume_measurePreserving_piCongrLeft _ _

/-- A row sorts into S exactly when some permutation puts it in order in S. -/
lemma sorting (S : Set (Row n)) :
    Set.preimage sorted S = Set.iUnion (fun p : Perm n =>
      {x : Row n | And (Monotone (Function.comp x p)) (S (Function.comp x p))}) := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  case mp => exact fun h => Exists.intro (Tuple.sort x) (And.intro (Tuple.monotone_sort x) h)
  case mpr =>
    intro h
    cases h with
    | intro p hp =>
      have e : Function.comp x p = sorted x := Tuple.comp_sort_eq_comp_iff_monotone.mpr hp.1
      change S (sorted x)
      rw [<- e]
      exact hp.2

/-- Sorting is measurable, including at rows with tied entries. -/
lemma meas_sort : Measurable (sorted (n := n)) := by
  intro S hS
  rw [sorting]
  exact MeasurableSet.iUnion fun p => (meas_mono.inter hS).preimage (perm_measure p).measurable

/-- Partition the cube by the sorting permutation, discarding the null set of ties. -/
theorem order_volume (S : Set (Row n)) (hS : MeasurableSet S) :
    volume {x | And (cube n x) (S (sorted x))} =
      (Fintype.card (Perm n) : ENNReal) * volume {x | And (ordered n 1 x) (S x)} := by
  classical
  let A : Set (Row n) := {x | And (ordered n 1 x) (S x)}
  have ma : MeasurableSet A := (meas_mono.inter meas_cube).inter hS
  -- Discard ties before adding the masses of the permutation regions.
  let D := {x : Row n | Function.Injective x}
  let part := fun p : Perm n => Inter.inter (Set.preimage (fun x => Function.comp x p) A) D
  have md : volume (Compl.compl D) = 0 := no_ties
  have mp (p : Perm n) : MeasurableSet (part p) :=
    (ma.preimage (perm_measure p).measurable).inter meas_injective
  have mass (p : Perm n) : volume (part p) = volume A :=
    (measure_inter_conull md).trans ((perm_measure p).measure_preimage ma.nullMeasurableSet)
  have eq (x : Row n) (p : Perm n) (h : part p x) : Function.comp x p = sorted x :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr h.1.1.1
  have disj : Pairwise (Function.onFun Disjoint part) := by
    intro p q ne
    apply Set.disjoint_left.mpr
    intro x hp hq
    apply ne
    apply Equiv.ext
    intro i
    exact hp.2 (congrFun ((eq x p hp).trans (eq x q hq).symm) i)
  have cover : Inter.inter {x | And (cube n x) (S (sorted x))} D = Set.iUnion part := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    case mp =>
      intro h
      exact Exists.intro (Tuple.sort x) (And.intro (And.intro
        (And.intro (Tuple.monotone_sort x) (fun i => h.1.1 _)) h.1.2) h.2)
    case mpr =>
      intro h
      cases h with
      | intro p hp =>
        have hc : cube n x := by
          intro i
          simpa [Function.comp] using hp.1.1.2 (p.symm i)
        have hs : S (sorted x) := by rw [<- eq x p hp]; exact hp.1.2
        exact And.intro (And.intro hc hs) hp.2
  rw [<- measure_inter_conull md, cover, measure_iUnion disj mp, tsum_fintype]
  simp only [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

end GapVolume
