import Synergetics.WalkOrbits

/-! # Displacement windows for the walk-history theorem -/
set_option autoImplicit false
namespace Synergetics.FCC.History

abbrev Window := Point → Prop

/-- A bound on the displacement after at most n steps. -/
def Reach (n : Nat) (p : Point) : Prop :=
  p.1.natAbs ≤ n ∧ p.2.1.natAbs ≤ n ∧ p.2.2.natAbs ≤ n ∧
  p.1.natAbs+p.2.1.natAbs+p.2.2.natAbs ≤ 2*n ∧
  (p.1+p.2.1+p.2.2)%2 = 0

def pull (d : Point) (B : Window) : Window := fun p => B (shift d p)

open Classical in
noncomputable def finish : Nat → Window → Window → Nat
  | 0, _, E => if E (0,0,0) then 1 else 0
  | n+1, B, E => if B (0,0,0) then
        (moves.map fun d => finish n (pull d B) (pull d E)).sum else 0

noncomputable def stay (n : Nat) (B : Window) : Nat := finish n B B

def H (p : Point) : Int := p.1+p.2.1+p.2.2
def J (p : Point) : Int := p.1+p.2.1-p.2.2
def K (p : Point) : Int := p.1-p.2.1+p.2.2
def L (p : Point) : Int := p.1-p.2.1-p.2.2
def X (p : Point) : Int := p.1
def Y (p : Point) : Int := p.2.1

def top (h : Int) : Window := fun p => H p ≤ 2*h
def sq (h k : Int) : Window := fun p => H p ≤ 2*h ∧ X p ≤ k
def diag (h k : Int) : Window := fun p => H p ≤ 2*h ∧ J p ≤ 2*k
def sqPlus (k u v : Int) : Window := fun p => sq 0 k p ∧ J p ≤ 2*u ∧ K p ≤ 2*v
def diagPlus (k u v : Int) : Window := fun p => diag 0 k p ∧ X p ≤ u ∧ Y p ≤ v


theorem reach_zero (n : Nat) : Reach n (0,0,0) := by
  simp only [Reach]; omega

theorem Reach.mono {n t : Nat} {p : Point} (h : Reach n p) (ht : n ≤ t) : Reach t p := by
  unfold Reach at *
  omega

theorem reach_start {p : Point} (h : Reach 0 p) : p = (0,0,0) := by
  obtain ⟨x,y,z⟩ := p
  simp only [Reach,Prod.mk.injEq] at *
  omega

theorem reach_step {n : Nat} {p d : Point} (hp : Reach n p) (hd : d ∈ moves) :
    Reach (n+1) (shift d p) := by
  have hm : ∀ e ∈ moves, Reach 1 e := by
    simp only [moves,List.mem_cons,List.not_mem_nil,or_false]
    intro e h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> unfold Reach <;> decide
  have hr := hm d hd
  have a := Int.natAbs_add_le d.1 p.1
  have b := Int.natAbs_add_le d.2.1 p.2.1
  have c := Int.natAbs_add_le d.2.2 p.2.2
  simp only [Reach,shift] at hr hp ⊢
  omega

theorem finish_step (n : Nat) (B E : Window) (h : B (0,0,0)) :
    finish (n+1) B E = (moves.map fun d => finish n (pull d B) (pull d E)).sum := by
  rw [finish, if_pos h]

theorem stay_zero (B : Window) (h : B (0,0,0)) : stay 0 B = 1 := by
  rw [stay,finish,if_pos h]

theorem stay_step (n : Nat) (B : Window) (h : B (0,0,0)) :
    stay (n+1) B = (moves.map fun d => stay n (pull d B)).sum :=
  finish_step n B B h

theorem stay_fail (n : Nat) (B : Window) (h : ¬ B (0,0,0)) : stay n B = 0 := by
  cases n <;> rw [stay,finish,if_neg h]

theorem finish_congr {n : Nat} {B C E F : Window}
    (hp : ∀ i, i < n → ∀ p, Reach i p → (B p ↔ C p))
    (he : ∀ p, Reach n p → (E p ↔ F p)) :
    finish n B E = finish n C F := by
  induction n generalizing B C E F with
  | zero =>
    have e := he _ (reach_zero 0)
    by_cases v : E (0,0,0)
    · rw [finish,finish,if_pos v,if_pos (e.mp v)]
    · rw [finish,finish,if_neg v,if_neg (fun h => v (e.mpr h))]
  | succ n ih =>
    have e := hp 0 (by omega) _ (reach_zero 0)
    by_cases v : B (0,0,0)
    · rw [finish_step _ _ _ v,finish_step _ _ _ (e.mp v)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro d hd
      apply ih
      · exact fun i hi p h => hp (i+1) (by omega) _ (reach_step h hd)
      · exact fun p h => he _ (reach_step h hd)
    · rw [finish,finish,if_neg v,if_neg (fun h => v (e.mpr h))]

theorem stay_congr {n : Nat} {B C : Window}
    (h : ∀ p, Reach n p → (B p ↔ C p)) : stay n B = stay n C :=
  finish_congr (fun _ hi p hp => h p (hp.mono (Nat.le_of_lt hi))) h

private theorem sum_pair {l : List Point} {f g r : Point → Nat}
    (h : ∀ d ∈ l, f d = g d + r d) :
    (l.map f).sum = (l.map g).sum + (l.map r).sum := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have a := h d (by simp)
    have b := ih (fun q hq => h q (List.mem_cons_of_mem d hq))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem finish_split {n : Nat} {B E F G : Window}
    (h : ∀ p, Reach n p → (E p ↔ F p ∨ G p) ∧ ¬(F p ∧ G p)) :
    finish n B E = finish n B F + finish n B G := by
  induction n generalizing B E F G with
  | zero =>
    have hh := h _ (reach_zero 0)
    by_cases hf : F (0,0,0)
    · have hg : ¬ G (0,0,0) := fun g => hh.2 ⟨hf,g⟩
      simp only [finish, if_pos (hh.1.mpr (.inl hf)), if_pos hf, if_neg hg, Nat.add_zero]
    by_cases hg : G (0,0,0)
    · simp only [finish, if_pos (hh.1.mpr (.inr hg)), if_neg hf, if_pos hg, Nat.zero_add]
    have he : ¬ E (0,0,0) := fun e => (hh.1.mp e).elim hf hg
    simp only [finish, if_neg he, if_neg hf, if_neg hg, Nat.add_zero]
  | succ n ih =>
    by_cases start : B (0,0,0)
    · rw [finish_step _ _ _ start, finish_step _ _ _ start, finish_step _ _ _ start]
      exact sum_pair (fun d hd => ih (fun p hp => h _ (reach_step hp hd)))
    · simp only [finish, if_neg start, Nat.add_zero]

theorem finish_zero {n : Nat} {B E : Window} (h : ∀ p, Reach n p → ¬E p) :
    finish n B E = 0 := by
  have h2 : finish n B E = finish n B E + finish n B E := by
    apply finish_split
    intro p hp
    simp [h p hp]
  omega

end Synergetics.FCC.History
