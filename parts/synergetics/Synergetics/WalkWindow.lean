import Synergetics.WalkOrbits

/-! # Displacement windows for the walk-history theorem -/

/-!
A window is a condition on the displacement from the starting
point. In `finish` the first condition holds at each time before
the last, including the start when the length is positive. The
second condition alone applies at the last time. Thus a walk can
end outside the first window.

Each step changes every coordinate by at most one. Its absolute coordinate sum is two
and its coordinate sum is even [Koutschan2013], p. 3, (1). These facts explain the bounds in
`Reach`. The proof of `finish_congr` needs only an upper bound on
where a walk can go. It never has to construct a path to every point
satisfying those bounds.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164
-/
set_option autoImplicit false
namespace Synergetics.FCC.History

/-- A test on integer displacement triples. -/
abbrev Window := Point → Prop

/-- A bound on the displacement after at most n steps. -/
def Reach (n : Nat) (p : Point) : Prop :=
  p.1.natAbs ≤ n ∧ p.2.1.natAbs ≤ n ∧ p.2.2.natAbs ≤ n ∧
  p.1.natAbs+p.2.1.natAbs+p.2.2.natAbs ≤ 2*n ∧
  (p.1+p.2.1+p.2.2)%2 = 0

/-- Test the old window after adding a prescribed first displacement. -/
def pull (d : Point) (B : Window) : Window := fun p => B (shift d p)

open Classical in
/-- Count walks obeying one window before the last step and an independent test at the endpoint. -/
noncomputable def finish : Nat → Window → Window → Nat
  | 0, _, E => if E (0,0,0) then 1 else 0
  | n+1, B, E => if B (0,0,0) then
        (moves.map fun d => finish n (pull d B) (pull d E)).sum else 0

/-- Use the same window at all times, including the endpoint. -/
noncomputable def stay (n : Nat) (B : Window) : Nat := finish n B B

/-- The sum of all three coordinates. -/
def H (p : Point) : Int := p.1+p.2.1+p.2.2
/-- The sum of the first two coordinates minus the third. -/
def J (p : Point) : Int := p.1+p.2.1-p.2.2
/-- The sum of the first and third coordinates minus the second. -/
def K (p : Point) : Int := p.1-p.2.1+p.2.2
/-- The first coordinate minus the other two. -/
def L (p : Point) : Int := p.1-p.2.1-p.2.2
/-- Project to the first coordinate. -/
def X (p : Point) : Int := p.1
/-- Project to the second coordinate. -/
def Y (p : Point) : Int := p.2.1

/-- Bound the sum of the three coordinates by twice the height. -/
def top (h : Int) : Window := fun p => H p ≤ 2*h
/-- Combine the upper diagonal bound with a first-coordinate bound. -/
def sq (h k : Int) : Window := fun p => H p ≤ 2*h ∧ X p ≤ k
/-- Impose two diagonal bounds that differ in the sign of the third coordinate. -/
def diag (h k : Int) : Window := fun p => H p ≤ 2*h ∧ J p ≤ 2*k
/-- Start with the zero-height and first-coordinate bounds, then bound two other diagonal forms. -/
def sqPlus (k u v : Int) : Window := fun p => sq 0 k p ∧ J p ≤ 2*u ∧ K p ≤ 2*v
/-- Start with two diagonal bounds at heights zero and k, then bound the first two coordinates. -/
def diagPlus (k u v : Int) : Window := fun p => diag 0 k p ∧ X p ≤ u ∧ Y p ≤ v


/-- Zero displacement satisfies the bounds at every length. -/
theorem reach_zero (n : Nat) : Reach n (0,0,0) := by
  simp only [Reach]; omega

/-- A larger step budget weakens the displacement bounds. -/
theorem Reach.mono {n t : Nat} {p : Point} (h : Reach n p) (ht : n ≤ t) : Reach t p := by
  unfold Reach at *
  omega

/-- The zero-step bounds force all coordinates to vanish. -/
theorem reach_start {p : Point} (h : Reach 0 p) : p = (0,0,0) := by
  obtain ⟨x,y,z⟩ := p
  simp only [Reach,Prod.mk.injEq] at *
  omega

/-- Adding a legal move preserves the bounds with one extra step. -/
theorem reach_step {n : Nat} {p d : Point} (hp : Reach n p) (hd : d ∈ moves) :
    Reach (n+1) (shift d p) := by
  -- Check that each possible direction satisfies the one-step bounds.
  have hm : ∀ e ∈ moves, Reach 1 e := by
    simp only [moves,List.mem_cons,List.not_mem_nil,or_false]
    intro e h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> unfold Reach <;> decide
  have hr := hm d hd
  -- Apply the absolute value triangle inequality separately to the three coordinates.
  have a := Int.natAbs_add_le d.1 p.1
  have b := Int.natAbs_add_le d.2.1 p.2.1
  have c := Int.natAbs_add_le d.2.2 p.2.2
  simp only [Reach,shift] at hr hp ⊢
  omega

/-- If the initial window allows the origin, sum over first moves with both windows translated. -/
theorem finish_step (n : Nat) (B E : Window) (h : B (0,0,0)) :
    finish (n+1) B E = (moves.map fun d => finish n (pull d B) (pull d E)).sum := by
  rw [finish, if_pos h]

/-- There is one stationary walk if the window contains the origin. -/
theorem stay_zero (B : Window) (h : B (0,0,0)) : stay 0 B = 1 := by
  rw [stay,finish,if_pos h]

/-- At an allowed start, split by the first direction and translate the common window. -/
theorem stay_step (n : Nat) (B : Window) (h : B (0,0,0)) :
    stay (n+1) B = (moves.map fun d => stay n (pull d B)).sum :=
  finish_step n B B h

/-- Excluding the starting point rules out every walk in the common window. -/
theorem stay_fail (n : Nat) (B : Window) (h : ¬ B (0,0,0)) : stay n B = 0 := by
  cases n <;> rw [stay,finish,if_neg h]

/-- Counts agree if the two pairs of tests agree on the displacement bounds at their respective times.
-/
theorem finish_congr {n : Nat} {B C E F : Window}
    (hp : ∀ i, i < n → ∀ p, Reach i p → (B p ↔ C p))
    (he : ∀ p, Reach n p → (E p ↔ F p)) :
    finish n B E = finish n C F := by
  induction n generalizing B C E F with
  | zero =>
    -- At length zero compare only the two endpoint tests.
    have e := he _ (reach_zero 0)
    by_cases v : E (0,0,0)
    · rw [finish,finish,if_pos v,if_pos (e.mp v)]
    · rw [finish,finish,if_neg v,if_neg (fun h => v (e.mpr h))]
  | succ n ih =>
    -- For positive length compare the initial tests before splitting into directions.
    have e := hp 0 (by omega) _ (reach_zero 0)
    by_cases v : B (0,0,0)
    · rw [finish_step _ _ _ v,finish_step _ _ _ (e.mp v)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro d hd
      -- Shift the bounds by the first move for the remaining prefix and endpoint.
      apply ih
      · exact fun i hi p h => hp (i+1) (by omega) _ (reach_step h hd)
      · exact fun p h => he _ (reach_step h hd)
    · rw [finish,finish,if_neg v,if_neg (fun h => v (e.mpr h))]

/-- Agreement on the final displacement bounds suffices for a single window used throughout. -/
theorem stay_congr {n : Nat} {B C : Window}
    (h : ∀ p, Reach n p → (B p ↔ C p)) : stay n B = stay n C :=
  finish_congr (fun _ hi p hp => h p (hp.mono (Nat.le_of_lt hi))) h

/-- A decomposition for every listed move adds up to a decomposition of the total. -/
private theorem sum_pair {l : List Point} {f g r : Point → Nat}
    (h : ∀ d ∈ l, f d = g d + r d) :
    (l.map f).sum = (l.map g).sum + (l.map r).sum := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    -- Split off the first term before applying the induction hypothesis.
    have a := h d (by simp)
    have b := ih (fun q hq => h q (List.mem_cons_of_mem d hq))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Disjoint endpoint cases within the final displacement bounds give additive counts. -/
theorem finish_split {n : Nat} {B E F G : Window}
    (h : ∀ p, Reach n p → (E p ↔ F p ∨ G p) ∧ ¬(F p ∧ G p)) :
    finish n B E = finish n B F + finish n B G := by
  induction n generalizing B E F G with
  | zero =>
    -- At the origin at most one endpoint test can succeed.
    have hh := h _ (reach_zero 0)
    by_cases hf : F (0,0,0)
    · have hg : ¬ G (0,0,0) := fun g => hh.2 ⟨hf,g⟩
      simp only [finish, if_pos (hh.1.mpr (.inl hf)), if_pos hf, if_neg hg, Nat.add_zero]
    by_cases hg : G (0,0,0)
    · simp only [finish, if_pos (hh.1.mpr (.inr hg)), if_neg hf, if_pos hg, Nat.zero_add]
    have he : ¬ E (0,0,0) := fun e => (hh.1.mp e).elim hf hg
    simp only [finish, if_neg he, if_neg hf, if_neg hg, Nat.add_zero]
  | succ n ih =>
    -- With steps remaining, the prefix test is common to all three counts.
    by_cases start : B (0,0,0)
    · rw [finish_step _ _ _ start, finish_step _ _ _ start, finish_step _ _ _ start]
      exact sum_pair (fun d hd => ih (fun p hp => h _ (reach_step hp hd)))
    · simp only [finish, if_neg start, Nat.add_zero]

/-- An endpoint condition false throughout the final displacement bounds gives a zero count. -/
theorem finish_zero {n : Nat} {B E : Window} (h : ∀ p, Reach n p → ¬E p) :
    finish n B E = 0 := by
  -- Split the empty endpoint choice into two copies of itself.
  have h2 : finish n B E = finish n B E + finish n B E := by
    apply finish_split
    intro p hp
    simp [h p hp]
  omega

end Synergetics.FCC.History
