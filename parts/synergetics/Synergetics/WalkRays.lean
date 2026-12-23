import Synergetics.WalkWindow

/-! # Comparison on finite windows by a straight walk -/

/-!
A window specifies which displacements a walk may visit. For
`stay_mono` it is enough to compare the two windows on the bounds
that a walk of the given length could reach. A single allowed move
repeated throughout the walk gives a witness for `stay_strict`
when the larger window admits every prefix and the smaller one
rejects the endpoint.

The twelve moves come from the face-centered cubic walk of
[Koutschan2013], Section 1.2. The window comparison uses the
local recurrence for walks that must stay inside.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164
-/
set_option autoImplicit false
namespace Synergetics.FCC.History

/-- Termwise comparison passes to the sum, strictly when any listed term improves. -/
private theorem sumcompare {l : List Point} {f g : Point → Nat}
    (h : ∀ d ∈ l, f d ≤ g d) :
    (l.map f).sum ≤ (l.map g).sum ∧
    (∀ d ∈ l, f d < g d → (l.map f).sum < (l.map g).sum) := by
  induction l with
  | nil => exact ⟨Nat.le_refl _,fun _ h => by cases h⟩
  | cons d l ih =>
    have a := h d (by simp)
    obtain ⟨b,c⟩ := ih (fun q hq => h q (List.mem_cons_of_mem d hq))
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    refine ⟨by omega,?_⟩
    intro q hq hlt
    -- A strict witness sits either at the head of the list or in the tail.
    rcases hq with rfl|m
    · omega
    · have := c q m hlt
      omega

/-- Inclusion on the bounded displacements gives a weak inequality of survival counts. -/
theorem stay_mono {n : Nat} {A B : Window} (h : ∀ p, Reach n p → A p → B p) :
    stay n A ≤ stay n B := by
  induction n generalizing A B with
  | zero =>
    by_cases ha : A (0,0,0)
    · rewrite [stay_zero _ ha, stay_zero _ (h _ (reach_zero _) ha)]; exact Nat.le_refl _
    · rw [stay_fail _ _ ha]; exact Nat.zero_le _
  | succ n ih =>
    -- If the origin is allowed, compare the shifted windows after each first move.
    by_cases ha : A (0,0,0)
    · rw [stay_step _ _ ha, stay_step _ _ (h _ (reach_zero _) ha)]
      exact (sumcompare (fun d hd => ih (fun p hp => h _ (reach_step hp hd)))).1
    · rw [stay_fail _ _ ha]; exact Nat.zero_le _

/-- Repeat the same displacement a specified number of times. -/
def ray (d : Point) (i : Nat) : Point := ((i:Int)*d.1,(i:Int)*d.2.1,(i:Int)*d.2.2)

/-- Zero repetitions start at the origin. -/
theorem ray_zero (d : Point) : ray d 0 = (0,0,0) := by simp [ray]

/-- One more repetition translates the previous displacement by the step. -/
theorem ray_succ (d : Point) (i : Nat) : ray d (i+1) = shift d (ray d i) := by
  simp only [ray, shift, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
  simp only [Prod.mk.injEq]
  omega

/-- A legal straight path missing its endpoint in the smaller window forces strict inequality. -/
theorem stay_strict {n : Nat} {A B : Window}
    (h : ∀ p, Reach n p → A p → B p)
    (d : Point) (hd : d ∈ moves) (ha : ¬ A (ray d n))
    (hb : ∀ i, i ≤ n → B (ray d i)) :
    stay n A < stay n B := by
  induction n generalizing A B with
  | zero =>
    have b := hb 0 (Nat.le_refl _)
    rw [ray_zero] at ha b
    rw [stay_fail _ _ ha, stay_zero _ b]
    decide
  | succ n ih =>
    have b := hb 0 (Nat.zero_le _)
    rw [ray_zero] at b
    rw [ray_succ] at ha
    -- Keep the chosen first step for the strict comparison at the shorter length.
    have lt : stay n (pull d A) < stay n (pull d B) := by
      apply ih (fun p hp => h _ (reach_step hp hd)) ha
      intro i hi
      have u := hb (i+1) (by omega)
      rw [ray_succ] at u
      exact u
    rw [stay_step _ _ b]
    -- Even when the smaller window rejects the origin, the witness still contributes to the larger
    -- count.
    by_cases a : A (0,0,0)
    · rw [stay_step _ _ a]
      have cmp : ∀ q ∈ moves, stay n (pull q A) ≤ stay n (pull q B) :=
        fun q hq => stay_mono (fun p hp => h _ (reach_step hp hq))
      exact (sumcompare (l := moves) (f := fun q => stay n (pull q A))
        (g := fun q => stay n (pull q B)) cmp).2 d hd lt
    · rw [stay_fail _ _ a]
      have cmp : ∀ q ∈ moves, 0 ≤ stay n (pull q B) := fun _ _ => Nat.zero_le _
      have z := (sumcompare (l := moves) (f := fun _ => 0)
        (g := fun q => stay n (pull q B)) cmp).2 d hd (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) z

/-- Restrict displacements to those that leave the translated point inside the solid. -/
def atSite (m : Nat) (p : Point) : Window := fun d => Inside m (shift p d)

/-- Counting displacements in the translated window recovers the site walk count. -/
theorem stay_atSite (m n : Nat) (p : Point) :
    stay n (atSite m p) = walks m n p := by
  have h : atSite m p (0,0,0) ↔ Inside m p := by simp [atSite,shift]
  induction n generalizing p with
  | zero =>
    by_cases hi : Inside m p
    · rw [stay_zero _ (h.mpr hi), walks, if_pos hi]
    · rw [stay_fail _ _ (fun a => hi (h.mp a)), walks, if_neg hi]
  | succ n ih =>
    by_cases hi : Inside m p
    · rw [stay_step _ _ (h.mpr hi), walks, if_pos hi]
      apply congrArg List.sum
      apply List.map_congr_left
      intro d _
      -- Moving the starting site and pulling back its window give the same restriction.
      have h' : pull d (atSite m p) = atSite m (shift p d) := by
        funext q
        simp only [pull,atSite,shift,Int.add_assoc]
      have ok : atSite m (shift p d) (0,0,0) ↔ Inside m (shift p d) := by simp [atSite,shift]
      exact (congrArg (stay n) h').trans (ih _ ok)
    · rw [stay_fail _ _ (fun a => hi (h.mp a)), walks, if_neg hi]

end Synergetics.FCC.History
