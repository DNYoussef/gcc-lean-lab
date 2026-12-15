import Synergetics.Vacancy

/-!
# Two vacancies and the first connecting walks

Until a walk can visit both deleted sites, their separate losses add.
At the first possible meeting time, the overlap consists exactly of
the walks joining them, counted in both directions.
-/
set_option autoImplicit false

namespace Synergetics.Vacancy.Graph
open Finset

variable {α : Type} [DecidableEq α] (G : Graph α) {a b : α}

/-- Number of walks starting at x that never visit either a or b. -/
def pairAvoid (a b : α) : Nat → α → Nat
  | 0, x => if x = a ∨ x = b then 0 else 1
  | n+1, x => if x = a ∨ x = b then 0 else ∑ y ∈ G.adj x, pairAvoid a b n y

/-- Global walk total in the graph with a and b both deleted. -/
def pairRemaining (a b : α) (n : Nat) : Nat :=
  ∑ x ∈ G.sites, G.pairAvoid a b n x

theorem pair_symm (a b : α) (n : Nat) :
    G.pairRemaining a b n = G.pairRemaining b a n := by
  have aux (t : Nat) (x : α) : G.pairAvoid a b t x = G.pairAvoid b a t x := by
    induction t generalizing x with
    | zero => simp only [pairAvoid,or_comm]
    | succ t ih =>
      simp only [pairAvoid,or_comm,ih]
  exact sum_congr rfl fun x _ => aux n x

private theorem hit_last_step (ha : a ∈ G.sites) (hb : b ∈ G.sites) (n : Nat) :
    G.hit b (n+1) a = ∑ y ∈ G.adj b, G.hit y n a := by
  induction n generalizing a with
  | zero =>
    simp only [hit,sum_ite_eq',sum_ite_eq,G.symm ha hb]
  | succ n ih =>
    rw [hit]
    calc
      _ = ∑ x ∈ G.adj a, ∑ y ∈ G.adj b, G.hit y n x :=
        sum_congr rfl fun _ hx => ih (G.closed ha hx)
      _ = _ := by rw [sum_comm]; simp only [hit]

theorem hit_symm (ha : a ∈ G.sites) (hb : b ∈ G.sites) (n : Nat) :
    G.hit b n a = G.hit a n b := by
  induction n generalizing a b with
  | zero => simp only [hit,eq_comm]
  | succ n ih =>
    rw [G.hit_last_step ha hb,hit]
    exact sum_congr rfl fun _ hy => ih ha (G.closed hb hy)

private theorem first_hit (n : Nat) (h : ∀ i < n, G.hit b i a = 0) :
    G.paths n a = G.avoid b n a + G.hit b n a := by
  rw [G.last_visit b, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [Nat.sub_zero,escape,mul_one]
  · intro i hi hn
    have := mem_range.mp hi
    rw [h _ (by omega),zero_mul]

private theorem pair_vertex (hne : a ≠ b) (n : Nat)
    (hab : ∀ i < n, G.hit b i a = 0) (hba : ∀ i < n, G.hit a i b = 0) (x : α) :
    G.pairAvoid a b n x + G.paths n x =
      G.avoid a n x + G.avoid b n x +
      (if x = a then G.hit b n a else 0) + (if x = b then G.hit a n b else 0) := by
  induction n generalizing x with
  | zero =>
    by_cases xa : x = a
    · subst x; simp [pairAvoid,avoid,paths,hit,hne]
    by_cases xb : x = b
    · subst x; simp [pairAvoid,avoid,paths,hit,Ne.symm hne]
    simp [pairAvoid,avoid,paths,xa,xb]
  | succ n ih =>
    by_cases xa : x = a
    · subst x
      have za : G.avoid a (n+1) a = 0 := by simp [avoid]
      have zp : G.pairAvoid a b (n+1) a = 0 := by simp [pairAvoid]
      simp only [zp,za,zero_add,if_pos rfl,if_neg hne,add_zero]
      exact G.first_hit _ hab
    by_cases xb : x = b
    · subst x
      have zb : G.avoid b (n+1) b = 0 := by simp [avoid]
      have zp : G.pairAvoid a b (n+1) b = 0 := by simp [pairAvoid]
      simp only [zp,zb,zero_add,if_neg (Ne.symm hne),if_pos rfl,add_zero]
      exact G.first_hit _ hba
    simp only [pairAvoid,avoid,paths,xa,xb,or_self,if_false,add_zero,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    have step := ih (fun i hi => hab i (by omega)) (fun i hi => hba i (by omega)) y
    simpa only [hab n (by omega),hba n (by omega),ite_self,add_zero] using step

theorem pair_balance (ha : a ∈ G.sites) (hb : b ∈ G.sites) (hne : a ≠ b) (n : Nat)
    (hab : ∀ i < n, G.hit b i a = 0) (hba : ∀ i < n, G.hit a i b = 0) :
    G.pairRemaining a b n + G.total n =
      G.remaining a n + G.remaining b n + G.hit b n a + G.hit a n b := by
  have h := sum_congr (s₁ := G.sites) rfl fun x _ => G.pair_vertex hne n hab hba x
  simp only [sum_add_distrib,sum_ite_eq_of_mem' _ _ (fun _ => G.hit b n a) ha,
    sum_ite_eq_of_mem' _ _ (fun _ => G.hit a n b) hb] at h
  exact h

theorem pair_twice (ha : a ∈ G.sites) (hb : b ∈ G.sites) (hne : a ≠ b) (n : Nat)
    (hab : ∀ i < n, G.hit b i a = 0) :
    G.pairRemaining a b n + G.total n =
      G.remaining a n + G.remaining b n + 2 * G.hit b n a := by
  have hba : ∀ i < n, G.hit a i b = 0 :=
    fun i hi => (G.hit_symm ha hb i).symm.trans (hab i hi)
  rw [G.pair_balance ha hb hne n hab hba, ← G.hit_symm ha hb n]
  omega

end Synergetics.Vacancy.Graph
