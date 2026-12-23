import Synergetics.WaveReflectionHub

/-!
# The two Coxeter mirror types in the FCC crystal

The representatives x = 0 and x = y suffice up to simultaneous signed
coordinate changes. With both sites on the same strict side, reflecting
the target to the opposite side strictly decreases the raw two-loop signal at
time 4m. The deleted-pair histories differ by that time if each candidate
deletes two distinct sites.

For the coordinate swap, a nearest edge can cross
without a vertex on the mirror. Such a step lands at the
reflected site. In `signal_swapXY_lt` the two possible waits
cover that case and let strictness propagate. For distinct
sites `history_ne_swapXY` then gives a difference in the
ordinary deletion totals by that time.

The comparison in [White2016], Theorem 1, uses a walk with
a holding step on a Coxeter Cayley graph. See also the
continuous-time and discrete versions in [LyonsWhite2023],
Theorems 2.9 and 2.11. The present counts allow the finite
crystal's boundary and use a fixed integer time.

References
[White2016] Graham White.
The weak Bruhat order for random walks on Coxeter groups.
Preprint, version 1, 2016. arxiv:1611.04098

[LyonsWhite2023] Russell Lyons and Graham White.
Monotonicity for continuous-time random walks.
The Annals of Probability 51, 1112-1138, 2023. doi:10.1214/22-AOP1615
-/

set_option autoImplicit false
namespace Synergetics.Vacancy.Wave
open Synergetics.FCC

/-- Exchange the first two coordinates and leave the third unchanged. -/
def swapXY (p : FCC.Point) : FCC.Point := (p.2.1,p.1,p.2.2)

variable {m : Nat} {p q r : FCC.Point}

/-- An involution respecting the step list, translation of steps and membership acts on the crystal
graph. -/
private theorem involution (f : FCC.Point → FCC.Point) (hf : ∀ x, f (f x) = x)
    (dirs : (moves.map f).Perm moves) (hs : ∀ x d, shift (f x) (f d) = f (shift x d))
    (hi : ∀ x, Inside m (f x) ↔ Inside m x) : IsAction m f f := by
  intro x hx
  refine ⟨(hi x).mpr hx,hf x,?_⟩
  -- Transport the possible directions first, then restrict the list to allowed endpoints.
  have a := (dirs.map (shift (f x))).filter (fun q => decide (Inside m q))
  have same : (fun q => decide (Inside m q)) ∘ f = (fun q => decide (Inside m q)) := by
    funext q
    simp only [Function.comp_apply, hi]
  rw [List.map_map] at a
  have e : shift (f x) ∘ f = f ∘ shift x := funext (hs x)
  rw [e, ← List.map_map, List.filter_map, same] at a
  exact a

/-- Check how far an allowed step can move toward and across either wall. -/
private theorem directions : ∀ d ∈ moves, -1 ≤ d.1 ∧ d.2.1 ≤ 1 ∧
    (d.1 = -1 → d.2.1 = 1 → d.2.2 = 0) := by decide

/-- Negating the first coordinate gives a mirror with strict side where that coordinate is positive. -/
theorem mirror_flipX (m : Nat) : Mirror m flipX (side 0) := by
  have inv : ∀ p, flipX (flipX p) = p := by intro p; simp only [flipX, Int.neg_neg]
  refine ⟨inv, involution flipX inv flip_moves ?_ ?_, ?_, ?_⟩
  · intros; simp only [shift, flipX, Int.neg_add]
  · intro; simp only [Inside, peak, mass, flipX, Int.natAbs_neg]
  · intro p pp
    simp only [side,flipX] at pp ⊢
    omega
  -- A unit change of the first coordinate can reach zero but cannot jump across it.
  · intro p pp r hr
    rw [crystal,List.mem_toFinset] at hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    have a := (directions d hd).1
    simp [side,flipX,shift,Prod.mk.injEq] at pp ⊢
    omega

/-- Swapping the first two coordinates gives a mirror with strict side where the first exceeds the
second. -/
theorem mirror_swapXY (m : Nat) : Mirror m swapXY (side 1) := by
  have inv : ∀ p, swapXY (swapXY p) = p := by intro p; rfl
  refine ⟨inv, involution swapXY inv (by decide) (by intros; rfl) ?_, ?_, ?_⟩
  · intro; simp only [Inside, swapXY, mass, peak, Nat.max_le, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm, and_assoc, and_comm, and_left_comm]
  · intro p pp
    simp only [side,swapXY] at pp ⊢
    omega
  -- Crossing from first larger to first smaller requires a gap of one and a step of minus one, one and
  -- zero.
  · rintro ⟨x,y,z⟩ pp r hr
    rw [crystal,List.mem_toFinset] at hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    have a := directions d hd
    simp [side,swapXY,shift,Prod.mk.injEq] at pp ⊢
    omega

/-- Reflecting the target across the first coordinate plane strictly lowers the signal for positive
first coordinates. -/
theorem signal_flipX_lt (hp : Inside m p) (hq : Inside m q) (pp : 0 < p.1) (pq : 0 < q.1) :
    signal m (4*m) p (flipX q) < signal m (4*m) p q := by
  have hm : 0 < m := by have := (peak_bounds hp).1; omega
  -- Choose the hub's first coordinate by parity.
  have c : ∃ a, center m 0 a 0 := by
    unfold center
    by_cases h : m%2=0
    · exact ⟨2, by omega⟩
    · exact ⟨1, by omega⟩
  obtain ⟨a,ha⟩ := c
  exact mirror_strict (mirror_flipX m) (side_hub ha) hp (.inl ⟨rfl,pp⟩) hq (.inl ⟨rfl,pq⟩)

/-- The signal is strictly larger before the swap when both first coordinates exceed their respective
second coordinates. -/
theorem signal_swapXY_lt (hp : Inside m p) (hq : Inside m q)
    (pp : p.2.1 < p.1) (pq : q.2.1 < q.1) :
    signal m (4*m) p (swapXY q) < signal m (4*m) p q := by
  have hm : 0 < m := by
    obtain ⟨hx,hy,_⟩ := peak_bounds hp
    by_contra! h
    have e : m = 0 := by omega
    rw [e,mul_zero] at hx hy
    simp only [Nat.le_zero,Int.natAbs_eq_zero] at hx hy
    rw [hx,hy] at pp
    exact lt_irrefl _ pp
  -- The diagonal hub has first coordinate one. Its second coordinate depends on parity.
  have c : ∃ b, center m 1 1 b := by
    unfold center
    by_cases h : m%2=0
    · exact ⟨-1, by omega⟩
    · exact ⟨0, by omega⟩
  obtain ⟨a,ha⟩ := c
  exact mirror_strict (mirror_swapXY m) (side_hub ha) hp (.inr ⟨rfl,pp⟩) hq (.inr ⟨rfl,pq⟩)

/-- Distinct sites on the positive side have a deletion history different from that after reflecting the
target. -/
theorem history_ne_flipX (hp : Inside m p) (hq : Inside m q) (hpq : p ≠ q)
    (pp : 0 < p.1) (pq : 0 < q.1) :
    ∃ i ≤ 4*m, deletedPair m p q i ≠ deletedPair m p (flipX q) i := by
  refine history_ne hp hq ((mirror_flipX m).action _ hq).1 hpq ?_ ?_
    (signal_flipX_lt hp hq pp pq)
  · intro e
    rw [e] at pp
    simp only [flipX] at pp
    omega
  · simp only [key,peak,low,mass,flipX,Int.natAbs_neg]

/-- Distinct sites on the ordered side have a deletion history different from that after swapping the
target coordinates. -/
theorem history_ne_swapXY (hp : Inside m p) (hq : Inside m q) (hpq : p ≠ q)
    (pp : p.2.1 < p.1) (pq : q.2.1 < q.1) :
    ∃ i ≤ 4*m, deletedPair m p q i ≠ deletedPair m p (swapXY q) i := by
  refine history_ne hp hq ((mirror_swapXY m).action _ hq).1 hpq ?_ ?_
    (signal_swapXY_lt hp hq pp pq)
  · intro e
    rw [e] at pp
    simp only [swapXY] at pp
    omega
  · simp only [key,peak,low,mass,swapXY,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,
      max_comm,max_assoc,max_left_comm,min_comm,min_assoc,min_left_comm]

end Synergetics.Vacancy.Wave

