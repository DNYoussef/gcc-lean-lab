import Discovery.Green
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Still patterns on a weighted network

Weights are symmetric and nonnegative. A pattern f is still when
lap A f = 0. A piece is a connected component of the graph whose edges are
the positive weights between distinct vertices.

This is a textbook theorem. Each piece of the network can sit at its own
constant level, and nothing else is still. Mathlib already proves the
unweighted case in SimpleGraph.LapMatrix. We add only the weighted form
in this library's terms and make no claim of originality.

The number of pieces is the zeroth Betti number of the graph viewed as
a one-dimensional complex (a topological interpretation only).
-/

noncomputable section
namespace Discovery.Green
open Finset
open scoped Classical

variable {I : Type*} {A : I -> I -> Real}

/-- Positive edges between distinct vertices. Diagonal entries have no effect. -/
def network (sym : forall i j, A i j = A j i) : SimpleGraph I where
  Adj i j := And (Ne i j) (0 < A i j)
  symm := by
    intro i j h
    exact And.intro (Ne.symm h.1) (by rw [sym]; exact h.2)
  loopless := by constructor; exact fun i h => h.1 rfl

variable [Fintype I]

/-- The weighted Laplacian as a real linear map. -/
def lapLinear (A : I -> I -> Real) : Module.End Real (I -> Real) where
  toFun := lap A
  map_add' f g := by
    funext i
    simp only [lap, Pi.add_apply, <- sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  map_smul' c f := by
    funext i
    simp only [lap, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

variable (sym : forall i j, A i j = A j i) (nn : forall i j, 0 <= A i j)
include sym nn

/-- For symmetric nonnegative weights, the Laplacian of f is zero exactly when
f agrees across every positively weighted edge. -/
theorem lap_zero_iff_edges (f : I -> Real) :
    Iff (lap A f = 0) (forall i j, 0 < A i j -> f i = f j) := by
  constructor
  case mp =>
    intro h i j hij
    have hz : form A f f = 0 := by simp [parts sym, h]
    simp only [form, mul_assoc, <- sq] at hz
    have term := (sum_eq_zero_iff_of_nonneg
      (fun e _ => mul_nonneg (weight_nn nn e) (sq_nonneg (f e.1 - f e.2)))).mp hz (i,j) (mem_univ _)
    have pos : 0 < weight A (i,j) := div_pos hij (by norm_num)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp term).resolve_left pos.ne'))
  case mpr =>
    intro h
    funext i
    apply sum_eq_zero
    intro j _
    cases (nn i j).eq_or_lt with
    | inl z => rw [<- z, zero_mul]
    | inr p => rw [h i j p, sub_self, mul_zero]

private theorem lap_zero_iff_matrix (f : I -> Real) :
    Iff (lap A f = 0) (((network sym).lapMatrix Real).mulVec f = 0) := by
  rw [lap_zero_iff_edges sym nn, SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj]
  constructor
  case mp => exact fun h i j e => h i j e.2
  case mpr =>
    intro h i j p
    by_cases e : i = j
    case pos => rw [e]
    case neg => exact h i j (And.intro e p)

/-- A pattern is still exactly when it is constant on each piece. -/
theorem lap_zero_iff_reachable (f : I -> Real) :
    Iff (lap A f = 0) (forall i j, (network sym).Reachable i j -> f i = f j) := by
  rw [lap_zero_iff_matrix sym nn, SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]

/-- The dimension of the space of still patterns equals the number of pieces:
each piece contributes one independent level. -/
theorem finrank_ker_lap :
    Module.finrank Real (LinearMap.ker (lapLinear A)) =
      Fintype.card (network sym).ConnectedComponent := by
  have same : LinearMap.ker (lapLinear A) =
      LinearMap.ker (Matrix.toLin' ((network sym).lapMatrix Real)) := by
    ext f
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.toLin'_apply]
    exact lap_zero_iff_matrix sym nn f
  rw [same, SimpleGraph.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]

/-- The network is connected exactly when it has a vertex and every still
pattern is constant. On the empty network constancy is vacuous and
connectedness is false. -/
theorem connected_iff_still_constant :
    Iff (network sym).Connected
      (And (Nonempty I) (forall f, lap A f = 0 -> forall i j, f i = f j)) := by
  constructor
  case mp =>
    intro h
    exact And.intro h.nonempty fun f hf i j =>
      (lap_zero_iff_reachable sym nn f).mp hf i j (h i j)
  case mpr =>
    intro h
    rw [SimpleGraph.connected_iff]
    refine And.intro ?_ h.1
    intro i j
    let c := (network sym).connectedComponentMk
    let f := fun k => if c i = c k then (1 : Real) else 0
    have hf : lap A f = 0 := by
      apply (lap_zero_iff_reachable sym nn f).mpr
      intro u v huv
      have e : c u = c v := SimpleGraph.ConnectedComponent.eq.mpr huv
      simp only [f, e]
    apply SimpleGraph.ConnectedComponent.eq.mp
    by_contra ne
    change Not (c i = c j) at ne
    have bad := h.2 f hf i j
    simp [f, ne] at bad

end Discovery.Green

namespace Discovery.Green

/-- Two pairs of vertices. The first coordinate selects the pair. -/
def twoPairs (x y : Prod Bool Bool) : Real :=
  if x.1 = y.1 then (if x.1 then 3 else 2) else 0

/-- The two edges have weights two and three. The diagonal is immaterial.
There are two pieces, so the space of still patterns has dimension two. -/
theorem twoPairs_finrank :
    Module.finrank Real (LinearMap.ker (lapLinear twoPairs)) = 2 := by
  have sym (x y) : twoPairs x y = twoPairs y x := by
    by_cases h : x.1 = y.1
    case pos => simp [twoPairs, h]
    case neg => simp [twoPairs, h, Ne.symm h]
  have nn (x y) : 0 <= twoPairs x y := by
    unfold twoPairs
    split_ifs <;> norm_num
  rw [finrank_ker_lap sym nn]
  let G := network sym
  let rep := fun b : Bool => G.connectedComponentMk (b, false)
  have inj : Function.Injective rep := by
    let f := fun x : Prod Bool Bool => if x.1 then (1 : Real) else 0
    have hf : lap twoPairs f = 0 := by
      apply (lap_zero_iff_edges sym nn f).mpr
      intro x y p
      by_cases h : x.1 = y.1
      case pos => simp [f, h]
      case neg => simp [twoPairs, h] at p
    intro a b e
    have he := (lap_zero_iff_reachable sym nn f).mp hf (a,false) (b,false)
      (SimpleGraph.ConnectedComponent.eq.mp e)
    cases a <;> cases b <;> first | rfl | (norm_num [f] at he)
  have surj : Function.Surjective rep := by
    intro c
    refine Quot.inductionOn c ?_
    intro x
    cases x with
    | mk b t =>
      change Exists fun a => rep a = G.connectedComponentMk (b,t)
      use b
      cases t
      case false => rfl
      case true =>
        apply SimpleGraph.ConnectedComponent.sound
        have edge : G.Adj (b,false) (b,true) := by
          cases b <;> norm_num [G, network, twoPairs]
        exact edge.reachable
  rw [Fintype.card_eq_nat_card]
  exact (Nat.card_eq_of_bijective rep (And.intro inj surj)).symm.trans (by simp)

/-- Without nonnegativity `lap_zero_iff_edges` fails: here the Laplacian of f
is zero, yet f differs across a positive edge. The witness is a path of two
positive edges plus one negative edge, which cancels the currents. -/
theorem signed_counterexample :
    Exists fun A : Fin 3 -> Fin 3 -> Real =>
      Exists fun f : Fin 3 -> Real =>
        And (forall i j, A i j = A j i)
          (And (A 0 2 < 0) (And (lap A f = 0) (And (0 < A 0 1) (Ne (f 0) (f 1))))) := by
  let A := fun i j : Fin 3 =>
    if i = j then (0 : Real) else if Or (i = 1) (j = 1) then 2 else -1
  let f := fun i : Fin 3 => (i.val : Real)
  refine Exists.intro A (Exists.intro f (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ ?_)))))
  all_goals
    first
    | intro i j; fin_cases i <;> fin_cases j <;> norm_num [A, Fin.ext_iff]
    | funext i; fin_cases i <;> norm_num [lap, Fin.sum_univ_three, A, f, Fin.ext_iff]
    | norm_num [A, f, Fin.ext_iff]

end Discovery.Green
