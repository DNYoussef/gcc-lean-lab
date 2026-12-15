
import Synergetics.WalkHistory
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # Color refinement from a uniform start

Every round retains the old color and the multiset of the neighbors'
colors. These exact nested pairs implement one-dimensional
Weisfeiler–Leman refinement without a hashing assumption.
-/

set_option autoImplicit false
namespace Synergetics.FCC.Refinement

def Color : Nat → Type
  | 0 => Unit
  | t+1 => Color t × Multiset (Color t)

def paint (m : Nat) : (t : Nat) → Point → Color t
  | 0, _ => ()
  | t+1, p => (paint m t p, ↑((neighbors m p).map (paint m t)))

def readCount : (t : Nat) → Color t → Nat
  | 0, _ => 1
  | t+1, c =>
    let v : Color t × Multiset (Color t) := c
    (v.2.map (readCount t)).sum

variable {m n : Nat} {p q : Point}

theorem read_paint (hp : Inside m p) (t : Nat) :
    readCount t (paint m t p) = walks m t p := by
  induction t generalizing p with
  | zero =>
    rw [walks,if_pos hp]
    rfl
  | succ t ih =>
    rw [neighbor_step hp,paint,readCount]
    change ((((neighbors m p).map (paint m t)).map (readCount t) : List Nat) : Multiset Nat).sum = _
    rw [Multiset.sum_coe,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact ih (of_decide_eq_true (List.mem_filter.mp hx).2)

theorem retained (e : paint m n p = paint m n q) (t : Nat) (ht : t ≤ n) :
    paint m t p = paint m t q := by
  induction n with
  | zero => exact (Nat.eq_zero_of_le_zero ht).symm ▸ e
  | succ r ih =>
    by_cases eq : t = r+1
    · subst t; exact e
    rw [paint,paint] at e
    exact ih (congrArg (Prod.fst (β := Multiset (Color r))) e) (by omega)

theorem invariant (hp : Inside m p) (ho : SameOrbit m p q) (t : Nat) :
    paint m t p = paint m t q := by
  obtain ⟨f,g,h,_,rfl,inv⟩ := ho
  clear inv
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [paint,paint]
    refine Prod.ext (ih hp) (Multiset.coe_eq_coe.mpr ?_)
    have he := ((h _ hp).2.2).map (paint m t)
    rw [List.map_map] at he
    have u : (neighbors m p).map (paint m t) =
        (neighbors m p).map (paint m t ∘ f) :=
      List.map_congr_left fun x hx => ih (of_decide_eq_true (List.mem_filter.mp hx).2)
    rw [u]
    exact he

theorem full_color (hp : Buffered m n p) (hq : Buffered m n q) :
    paint m n p = paint m n q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have aux (x : Point) (hx : Buffered m (n+1) x) :
        (neighbors m x).map (paint m n) = List.replicate 12 (paint m n p) := by
      have a := ((buffer_iff ..).mp hx).2
      have h : neighbors m x = moves.map (shift x) := by
        apply List.filter_eq_self.mpr
        intro y hy
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
        have hy := a d hd
        apply decide_eq_true
        unfold Buffered at hy
        unfold Inside
        omega
      rw [h,List.map_map]
      have e : moves.map (paint m n ∘ shift x) =
          moves.map (fun _ => paint m n p) := by
        apply List.map_congr_left
        intro d hd
        exact ih (a _ hd) (by unfold Buffered at hp ⊢; omega)
      rw [e,List.map_const',moves_length]
    rw [paint,paint,aux _ hp,aux _ hq]
    have u := ih (p := p) (q := q) (by unfold Buffered at hp ⊢; omega)
      (by unfold Buffered at hq ⊢; omega)
    rw [u]

/-- Exact threshold for color refinement on these graphs. -/
theorem sharp (hm : 0 < m) (t : Nat) :
    (∀ p q, Inside m p → Inside m q →
      (paint m t p = paint m t q ↔ SameOrbit m p q)) ↔ depth m ≤ t := by
  constructor
  · intro test
    by_cases good : depth m ≤ t
    · exact good
    obtain ⟨x,y,hx,hy,ne,fx,fy⟩ := early_collision hm (Nat.lt_of_not_ge good)
    have e := full_color ((full_iff ..).mp fx) ((full_iff ..).mp fy)
    exact False.elim (ne ((orbit_iff_key_all hm hx hy).mp ((test x y hx hy).mp e)))
  · intro le p q hp hq
    refine ⟨fun e => (history_iff_orbit hm hp hq).mp ?_,fun h => invariant hp h _⟩
    intro i hi
    rw [← read_paint hp,← read_paint hq,retained e i (Nat.le_trans hi le)]

end Synergetics.FCC.Refinement
