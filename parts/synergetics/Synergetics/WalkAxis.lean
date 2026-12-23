import Synergetics.WalkOrbits

/-!
# Strict separation on coordinate lines

Reflect the first coordinate of each move until the two walkers meet.
After meeting, use identical continuations. An extremal ray gives strict loss when
the outer path exits while its reflected partner can still continue. An earlier
exit shared by both paths need not distinguish them.

The twelve steps in [Koutschan2013], p. 3, (1), change the first
coordinate by at most one. Reflecting that coordinate permutes all twelve moves,
fixing the four whose first coordinate is zero. In `axis_mono` the two starts have the same
parity. Their gap is therefore even, and the paired moves can
close it without passing through each other.

To see a strict loss, `ray_lt` increases the first and third
coordinates together. When the outer path leaves the cluster its
partner can still move back and forth on an edge. The ordering
and depth assumptions in `axis_strict` ensure this exit occurs
by the chosen round. The comparison uses the finite cluster walls.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164
-/

set_option autoImplicit false
namespace Synergetics.FCC

/-- A start outside the cluster contributes no walks of any length. -/
theorem outside {m : Nat} {p : Point} (hp : ¬ Inside m p) (t : Nat) :
    walks m t p = 0 := by
  cases t <;> rw [walks, if_neg hp]

/-- Termwise inequalities compare the sums, strictly if one listed term is strict. -/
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
    -- Locate a strict term either at the head or in the remaining list.
    rcases List.mem_cons.mp he with rfl|he'
    · omega
    · have := h₂.2 e he' gt
      omega

/-- Alternating between two adjacent sites gives positive counts at both ends for every length. -/
private theorem extend_edge (m t : Nat) (p q d e : Point)
    (hp : Inside m p) (hq : Inside m q)
    (hd : d ∈ moves) (he : e ∈ moves) (ha : shift p d = q) (hb : shift q e = p) :
    0 < walks m t p ∧ 0 < walks m t q := by
  -- A single step to a site with a positive count gives a positive term at the start.
  have go (t : Nat) (u v s : Point) (hu : Inside m u) (hs : s ∈ moves)
      (hs' : shift u s = v) (hv : 0 < walks m t v) : 0 < walks m (t+1) u := by
    rw [walks, if_pos hu]
    have h := (sums_mono moves (fun _ => 0) (fun a => walks m t (shift u a))
      (fun _ _ => Nat.zero_le _)).2 s hs (by rw [hs']; exact hv)
    exact h
  -- Extend the two walks in opposite directions at each induction step.
  induction t with
  | zero => simp only [walks, if_pos hp, if_pos hq]; decide
  | succ t ih => exact ⟨go t p q d hp hd ha ih.2, go t q p e hq he hb ih.1⟩

/-- Moving to a first coordinate of smaller absolute value and the same parity preserves membership. -/
private theorem inner_mem {m : Nat} {x u b c : Int}
    (hx : u ≤ x) (hs : 0 ≤ x+u) (he : x%2 = u%2)
    (hp : Inside m (x,b,c)) : Inside m (u,b,c) := by
  have v : u.natAbs ≤ x.natAbs := by omega
  have w : u.natAbs % 2 = x.natAbs % 2 := by omega
  simp only [Inside, peak, mass, Nat.max_le] at hp ⊢
  omega

/-- No allowed move decreases the first coordinate by more than one. -/
private theorem small_x (d : Point) (hd : d ∈ moves) : -1 ≤ d.1 := by
  simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with a|a|a|a|a|a|a|a|a|a|a|a <;> subst d <;> decide

/-- Pair each first step with its reflection to transfer weak or strict inequalities to the next round.
-/
private theorem paired (m t : Nat) (x u b c : Int)
    (hp : Inside m (x,b,c)) (hq : Inside m (u,b,c))
    (pair : ∀ d ∈ moves, walks m t (shift (x,b,c) d) ≤
        walks m t (shift (u,b,c) (flipX d))) :
    walks m (t+1) (x,b,c) ≤ walks m (t+1) (u,b,c) ∧
    (∀ d ∈ moves, walks m t (shift (x,b,c) d) <
        walks m t (shift (u,b,c) (flipX d)) →
        walks m (t+1) (x,b,c) < walks m (t+1) (u,b,c)) := by
  -- Reorder the second sum using the permutation of reflected moves.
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
    -- An outside start contributes zero. Once the starts coincide, no reflection is needed.
    by_cases h : Inside m (x,b,c)
    · by_cases e : u=x
      · subst u; exact Nat.le_refl _
      -- Before meeting, the positive even gap is at least two.
      refine (paired m t x u b c h (inner_mem hx hs he h) ?_).1
      intro d hd
      have := small_x d hd
      simp only [shift, flipX]
      apply ih <;> omega
    · rw [outside h]; exact Nat.zero_le _

/-- An outward ray crossing a coordinate or diagonal bound by the given time forces a strict count
difference. -/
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
    -- First obtain the weak inequalities for all twelve pairs.
    have matchStep : ∀ d ∈ moves, walks m t (shift (x,b,c) d) ≤
        walks m t (shift (u,b,c) (flipX d)) := by
      intro d hd
      have := small_x d hd
      simp only [shift, flipX]
      apply axis_mono <;> omega
    -- Follow the step increasing the first and third coordinates to make one pair strict.
    apply (paired m t x u b c hp hq matchStep).2 (1,0,1) (by decide)
    simp only [shift, flipX, Int.add_zero]
    by_cases hin : Inside m (x+1,b,c+1)
    · apply ih (x+1) (u + -1) (c+1) <;> first | assumption | omega
    · rw [outside hin]
      -- At the outer exit the reflected point still meets every bound.
      have hnew : Inside m (u + -1,b,c+1) := by
        simp only [Inside, peak, mass, Nat.max_le] at hp hq ⊢
        have small : (u + -1).natAbs + 1 ≤ x.natAbs := by omega
        have cy : (c+1).natAbs = c.natAbs+1 := by omega
        have ux : (u + -1).natAbs % 2 = (u.natAbs + 1)%2 := by omega
        omega
      -- The reverse step and the previous site provide an edge for any remaining time.
      exact (extend_edge m t _ _ (1,0,-1) (-1,0,1) hnew hq (by decide) (by decide)
        (by simp only [shift, Prod.mk.injEq]; omega) (by simp [shift])).1

/-- For two inside starts with 0 <= u < x and 0 <= c <= b, the count at (x,b,c) is
strictly smaller than the count at (u,b,c) from depth m onward. -/
theorem axis_strict {m t : Nat} {x u b c : Int}
    (hp : Inside m (x,b,c)) (hq : Inside m (u,b,c))
    (hu : 0 ≤ u) (hx : u < x) (hc : 0 ≤ c) (hb : c ≤ b)
    (ht : depth m ≤ t) :
    walks m t (x,b,c) < walks m t (u,b,c) := by
  -- Both sites have the same cluster parity, hence their first coordinates agree modulo two.
  have he : x%2 = u%2 := by
    simp only [Inside, mass] at hp hq
    omega
  unfold depth at ht
  apply ray_lt m t x u b c (by omega) (by omega) he (by omega) hc (by omega) hp
  right
  omega

end Synergetics.FCC
