
import Synergetics.WalkHistory
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # Color refinement from a uniform start

Every round retains the old color and the multiset of the neighbors'
colors. These exact nested pairs implement one-dimensional
Weisfeiler–Leman refinement without a hashing assumption.

Start all sites with one color. The new color stores the old
color and the multiset of neighbor colors. See [DellEtAl2018],
Section 3.1. The decoder `readCount` sums the counts from neighboring colors at each step.
For a site in the crystal, `read_paint` proves it returns the walk count. Compare
[VerbitskyZhukovskii2025], Lemma 3.1, which marks one target.
Here every endpoint counts.

For positive m, `sharp` gives the first round whose colors
classify all sites up to graph automorphisms. It is the integer
part of three halves of m. At each earlier round t, two sites in distinct orbits have
all twelve moves available through length t and therefore still have the same color.

References
[VerbitskyZhukovskii2025] Oleg Verbitsky and Maksim Zhukovskii.
Canonization of a random circulant graph by counting walks.
Preprint, version 3, 2025. arxiv:2310.05788

[DellEtAl2018] Holger Dell, Martin Grohe and Gaurav Rattan.
Lovasz Meets Weisfeiler and Leman.
LIPIcs 107, ICALP, article 40, 2018. doi:10.4230/LIPIcs.ICALP.2018.40
-/

set_option autoImplicit false
namespace Synergetics.FCC.Refinement

/-- A nested pair records the previous round and the multiset of adjacent colors. -/
def Color : Nat → Type
  | 0 => Unit
  | t+1 => Color t × Multiset (Color t)

/-- Assign the same initial color everywhere, then refine by the colors of the neighbors. -/
def paint (m : Nat) : (t : Nat) → Point → Color t
  | 0, _ => ()
  | t+1, p => (paint m t p, ↑((neighbors m p).map (paint m t)))

/-- Interpret a color as a total by assigning one to the initial color and summing over neighbors. -/
def readCount : (t : Nat) → Color t → Nat
  | 0, _ => 1
  | t+1, c =>
    let v : Color t × Multiset (Color t) := c
    (v.2.map (readCount t)).sum

variable {m n : Nat} {p q : Point}

/-- Reading the color of an inside site gives its rooted walk count at that length. -/
theorem read_paint (hp : Inside m p) (t : Nat) :
    readCount t (paint m t p) = walks m t p := by
  induction t generalizing p with
  | zero =>
    rw [walks,if_pos hp]
    rfl
  | succ t ih =>
    -- Rewrite the next walk count as a neighbor sum and decode the same multiset.
    rw [neighbor_step hp,paint,readCount]
    change ((((neighbors m p).map (paint m t)).map (readCount t) : List Nat) : Multiset Nat).sum = _
    rw [Multiset.sum_coe,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact ih (of_decide_eq_true (List.mem_filter.mp hx).2)

/-- Equal colors retain equality of all earlier colors. -/
theorem retained (e : paint m n p = paint m n q) (t : Nat) (ht : t ≤ n) :
    paint m t p = paint m t q := by
  induction n with
  | zero => exact (Nat.eq_zero_of_le_zero ht).symm ▸ e
  | succ r ih =>
    by_cases eq : t = r+1
    · subst t; exact e
    rw [paint,paint] at e
    exact ih (congrArg (Prod.fst (β := Multiset (Color r))) e) (by omega)

/-- An automorphism of the crystal preserves every round of colors. -/
theorem invariant (hp : Inside m p) (ho : SameOrbit m p q) (t : Nat) :
    paint m t p = paint m t q := by
  obtain ⟨f,g,h,_,rfl,inv⟩ := ho
  clear inv
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [paint,paint]
    refine Prod.ext (ih hp) (Multiset.coe_eq_coe.mpr ?_)
    -- The automorphism permutes the neighbor list, so multiplicities agree.
    have he := ((h _ hp).2.2).map (paint m t)
    rw [List.map_map] at he
    have u : (neighbors m p).map (paint m t) =
        (neighbors m p).map (paint m t ∘ f) :=
      List.map_congr_left fun x hx => ih (of_decide_eq_true (List.mem_filter.mp hx).2)
    rw [u]
    exact he

/-- Sufficiently buffered starts have equal colors because every move remains available. -/
theorem full_color (hp : Buffered m n p) (hq : Buffered m n q) :
    paint m n p = paint m n q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    -- Every buffered site has the same multiset of twelve previous colors.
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
      -- After each move the induction hypothesis applies for one fewer round.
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
    -- Use the two buffered sites in distinct key classes as an early collision.
    obtain ⟨x,y,hx,hy,ne,fx,fy⟩ := early_collision hm (Nat.lt_of_not_ge good)
    have e := full_color ((full_iff ..).mp fx) ((full_iff ..).mp fy)
    exact False.elim (ne ((orbit_iff_key_all hm hx hy).mp ((test x y hx hy).mp e)))
  · intro le p q hp hq
    -- Decode the earlier counts retained in the common color and apply the history theorem.
    refine ⟨fun e => (history_iff_orbit hm hp hq).mp ?_,fun h => invariant hp h _⟩
    intro i hi
    rw [← read_paint hp,← read_paint hq,retained e i (Nat.le_trans hi le)]

end Synergetics.FCC.Refinement
