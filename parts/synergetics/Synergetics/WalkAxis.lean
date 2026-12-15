import Synergetics.WalkOrbits

/-!
# Strict separation on coordinate lines

Reflect the first coordinate of each move until the two walkers meet.
At an equality we can use identical future walks. An extremal ray witnesses
strict loss at the first possible exit time.
-/

set_option autoImplicit false
namespace Synergetics.FCC

theorem outside {m : Nat} {p : Point} (hp : ¬ Inside m p) (t : Nat) :
    walks m t p = 0 := by
  cases t <;> rw [walks, if_neg hp]

private theorem sums_mono (l : List Point) (f g : Point → Nat)
    (h : ∀ d ∈ l, f d ≤ g d) :
    (l.map f).sum ≤ (l.map g).sum ∧
    (∀ d ∈ l, f d < g d → (l.map f).sum < (l.map g).sum) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have h₁ := h d (by simp)
    have h₂ := ih (fun e he => h e (List.mem_cons_of_mem d he))
    simp only [List.map_cons, List.sum_cons]
    refine ⟨Nat.add_le_add h₁ h₂.1, ?_⟩
    intro e he gt
    rcases List.mem_cons.mp he with rfl|he'
    · omega
    · have := h₂.2 e he' gt
      omega

private theorem extend_edge (m t : Nat) (p q d e : Point)
    (hp : Inside m p) (hq : Inside m q)
    (hd : d ∈ moves) (he : e ∈ moves) (ha : shift p d = q) (hb : shift q e = p) :
    0 < walks m t p ∧ 0 < walks m t q := by
  have go (t : Nat) (u v s : Point) (hu : Inside m u) (hs : s ∈ moves)
      (hs' : shift u s = v) (hv : 0 < walks m t v) : 0 < walks m (t+1) u := by
    rw [walks, if_pos hu]
    have h := (sums_mono moves (fun _ => 0) (fun a => walks m t (shift u a))
      (fun _ _ => Nat.zero_le _)).2 s hs (by rw [hs']; exact hv)
    exact h
  induction t with
  | zero => simp only [walks, if_pos hp, if_pos hq]; decide
  | succ t ih => exact ⟨go t p q d hp hd ha ih.2, go t q p e hq he hb ih.1⟩

private theorem inner_mem {m : Nat} {x u b c : Int}
    (hx : u ≤ x) (hs : 0 ≤ x+u) (he : x%2 = u%2)
    (hp : Inside m (x,b,c)) : Inside m (u,b,c) := by
  have v : u.natAbs ≤ x.natAbs := by omega
  have w : u.natAbs % 2 = x.natAbs % 2 := by omega
  simp only [Inside, peak, mass, Nat.max_le] at hp ⊢
  omega

private theorem small_x (d : Point) (hd : d ∈ moves) : -1 ≤ d.1 := by
  simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with a|a|a|a|a|a|a|a|a|a|a|a <;> subst d <;> decide

private theorem paired (m t : Nat) (x u b c : Int)
    (hp : Inside m (x,b,c)) (hq : Inside m (u,b,c))
    (pair : ∀ d ∈ moves, walks m t (shift (x,b,c) d) ≤
        walks m t (shift (u,b,c) (flipX d))) :
    walks m (t+1) (x,b,c) ≤ walks m (t+1) (u,b,c) ∧
    (∀ d ∈ moves, walks m t (shift (x,b,c) d) <
        walks m t (shift (u,b,c) (flipX d)) →
        walks m (t+1) (x,b,c) < walks m (t+1) (u,b,c)) := by
  rw [walks, if_pos hp, walks, if_pos hq,
    ← perm_sum (flip_moves.map (fun d => walks m t (shift (u,b,c) d))),
    List.map_map]
  exact sums_mono _ _ _ pair

/-- A nonnegative midpoint and matching parity allow an order-preserving
reflection. The walkers need not both start inside the solid. -/
theorem axis_mono (m t : Nat) (x u b c : Int)
    (hx : u ≤ x) (hs : 0 ≤ x+u) (he : x%2 = u%2) :
    walks m t (x,b,c) ≤ walks m t (u,b,c) := by
  induction t generalizing x u b c with
  | zero =>
    by_cases h : Inside m (x,b,c)
    · rewrite [walks, walks, if_pos h, if_pos (inner_mem hx hs he h)]; decide
    · rw [outside h]; exact Nat.zero_le _
  | succ t ih =>
    by_cases h : Inside m (x,b,c)
    · by_cases e : u=x
      · subst u; exact Nat.le_refl _
      refine (paired m t x u b c h (inner_mem hx hs he h) ?_).1
      intro d hd
      have := small_x d hd
      simp only [shift, flipX]
      apply ih <;> omega
    · rw [outside h]; exact Nat.zero_le _

private theorem ray_lt (m t : Nat) (x u b c : Int)
    (hx : u+2 ≤ x) (hs : 2 ≤ x+u) (he : x%2 = u%2)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : c+2 ≤ m+x+b)
    (hp : Inside m (x,b,c))
    (exit : 2*(m:Int) < x+t ∨ 3*(m:Int) < x+b+c+2*t) :
    walks m t (x,b,c) < walks m t (u,b,c) := by
  induction t generalizing x u c with
  | zero =>
    simp only [Inside, peak, mass, Nat.max_le] at hp
    omega
  | succ t ih =>
    have hq := inner_mem (by omega) (by omega) he hp
    have matchStep : ∀ d ∈ moves, walks m t (shift (x,b,c) d) ≤
        walks m t (shift (u,b,c) (flipX d)) := by
      intro d hd
      have := small_x d hd
      simp only [shift, flipX]
      apply axis_mono <;> omega
    apply (paired m t x u b c hp hq matchStep).2 (1,0,1) (by decide)
    simp only [shift, flipX, Int.add_zero]
    by_cases hin : Inside m (x+1,b,c+1)
    · apply ih (x+1) (u + -1) (c+1) <;> first | assumption | omega
    · rw [outside hin]
      have hnew : Inside m (u + -1,b,c+1) := by
        simp only [Inside, peak, mass, Nat.max_le] at hp hq ⊢
        have small : (u + -1).natAbs + 1 ≤ x.natAbs := by omega
        have cy : (c+1).natAbs = c.natAbs+1 := by omega
        have ux : (u + -1).natAbs % 2 = (u.natAbs + 1)%2 := by omega
        omega
      exact (extend_edge m t _ _ (1,0,-1) (-1,0,1) hnew hq (by decide) (by decide)
        (by simp only [shift, Prod.mk.injEq]; omega) (by simp [shift])).1

/-- Two unequal nonnegative first coordinates with the other two fixed
are strictly distinguished at the proposed depth and at every later time.
The other coordinates are in descending order to choose an outward ray. -/
theorem axis_strict {m t : Nat} {x u b c : Int}
    (hp : Inside m (x,b,c)) (hq : Inside m (u,b,c))
    (hu : 0 ≤ u) (hx : u < x) (hc : 0 ≤ c) (hb : c ≤ b)
    (ht : depth m ≤ t) :
    walks m t (x,b,c) < walks m t (u,b,c) := by
  have he : x%2 = u%2 := by
    simp only [Inside, mass] at hp hq
    omega
  unfold depth at ht
  apply ray_lt m t x u b c (by omega) (by omega) he (by omega) hc (by omega) hp
  right
  omega

end Synergetics.FCC
