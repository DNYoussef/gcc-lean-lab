import Synergetics.Vacancy

/-!
# Two vacancies and the first connecting walks

Until a walk can visit both deleted sites, their separate losses add.
At the first possible meeting time, the overlap consists exactly of
the walks joining them, counted in both directions.

A walk visiting both sites contributes to both individual losses.
The joint loss should count that walk just once. For the same
coverage convention see [AngrimanEtAl2020], author copy p. 3,
Definition 2.1 and the proof of Proposition 2.2. Their score sums
weighted counts. Here `pair_balance` fixes a single length.

Suppose the sites are distinct and no shorter walk joins them.
A walk visiting both has to start at one and end at the other,
since even a single extra step would give a shorter connection.
Symmetry then gives the factor of two in `pair_twice`. The formula
also applies before any connection exists, with zero correction.

References
[AngrimanEtAl2020] Eugenio Angriman, Alexander van der Grinten, Aleksandar Bojchevski, Daniel
Zugner, Stephan Gunnemann and Henning Meyerhenke.
Group Centrality Maximization for Large-scale Graphs.
SIAM ALENEX, 56-69, 2020. doi:10.1137/1.9781611976007.5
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

/-- The order of the two deletions does not affect the surviving total. -/
theorem pair_symm (a b : α) (n : Nat) :
    G.pairRemaining a b n = G.pairRemaining b a n := by
  -- Exchange the two tests at every stage of the avoidance recurrence.
  have aux (t : Nat) (x : α) : G.pairAvoid a b t x = G.pairAvoid b a t x := by
    induction t generalizing x with
    | zero => simp only [pairAvoid,or_comm]
    | succ t ih =>
      simp only [pairAvoid,or_comm,ih]
  exact sum_congr rfl fun x _ => aux n x

/-- Count walks to b by summing over their penultimate vertices. -/
private theorem hit_last_step (ha : a ∈ G.sites) (hb : b ∈ G.sites) (n : Nat) :
    G.hit b (n+1) a = ∑ y ∈ G.adj b, G.hit y n a := by
  -- The one-step case uses symmetry of adjacency.
  induction n generalizing a with
  | zero =>
    simp only [hit,sum_ite_eq',sum_ite_eq,G.symm ha hb]
  | succ n ih =>
    -- Expand the first step and then exchange the first and last neighbor sums.
    rw [hit]
    calc
      _ = ∑ x ∈ G.adj a, ∑ y ∈ G.adj b, G.hit y n x :=
        sum_congr rfl fun _ hx => ih (G.closed ha hx)
      _ = _ := by rw [sum_comm]; simp only [hit]

/-- Reversing a walk between two sites preserves its length. -/
theorem hit_symm (ha : a ∈ G.sites) (hb : b ∈ G.sites) (n : Nat) :
    G.hit b n a = G.hit a n b := by
  induction n generalizing a b with
  | zero => simp only [hit,eq_comm]
  | succ n ih =>
    -- Match the last step of the forward walk with the first step of the reversed walk.
    rw [G.hit_last_step ha hb,hit]
    exact sum_congr rfl fun _ hy => ih ha (G.closed hb hy)

/-- Without a shorter connection, a walk from a that visits b can reach b only at the end. -/
private theorem first_hit (n : Nat) (h : ∀ i < n, G.hit b i a = 0) :
    G.paths n a = G.avoid b n a + G.hit b n a := by
  -- In the last-visit formula a positive suffix length would force a shorter connection.
  rw [G.last_visit b, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [Nat.sub_zero,escape,mul_one]
  · intro i hi hn
    have := mem_range.mp hi
    rw [h _ (by omega),zero_mul]

/-- At a fixed start the only possible overlap terms come from starting at one of the two sites. -/
private theorem pair_vertex (hne : a ≠ b) (n : Nat)
    (hab : ∀ i < n, G.hit b i a = 0) (hba : ∀ i < n, G.hit a i b = 0) (x : α) :
    G.pairAvoid a b n x + G.paths n x =
      G.avoid a n x + G.avoid b n x +
      (if x = a then G.hit b n a else 0) + (if x = b then G.hit a n b else 0) := by
  induction n generalizing x with
  | zero =>
    -- At length zero the two excluded starting points are distinct.
    by_cases xa : x = a
    · subst x; simp [pairAvoid,avoid,paths,hit,hne]
    by_cases xb : x = b
    · subst x; simp [pairAvoid,avoid,paths,hit,Ne.symm hne]
    simp [pairAvoid,avoid,paths,xa,xb]
  | succ n ih =>
    -- At either excluded start a path meeting the other site uses its final step to get there.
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
    -- Any other starting point spends a step before it can visit either site.
    simp only [pairAvoid,avoid,paths,xa,xb,or_self,if_false,add_zero,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    -- The shorter length removes both connecting terms in the induction hypothesis.
    have step := ih (fun i hi => hab i (by omega)) (fun i hi => hba i (by omega)) y
    simpa only [hab n (by omega),hba n (by omega),ite_self,add_zero] using step

/-- Sum the two single-deletion totals and add both directions of the possible connecting walks. -/
theorem pair_balance (ha : a ∈ G.sites) (hb : b ∈ G.sites) (hne : a ≠ b) (n : Nat)
    (hab : ∀ i < n, G.hit b i a = 0) (hba : ∀ i < n, G.hit a i b = 0) :
    G.pairRemaining a b n + G.total n =
      G.remaining a n + G.remaining b n + G.hit b n a + G.hit a n b := by
  -- Summing over all starts selects the two endpoint contributions once each.
  have h := sum_congr (s₁ := G.sites) rfl fun x _ => G.pair_vertex hne n hab hba x
  simp only [sum_add_distrib,sum_ite_eq_of_mem' _ _ (fun _ => G.hit b n a) ha,
    sum_ite_eq_of_mem' _ _ (fun _ => G.hit a n b) hb] at h
  exact h

/-- For distinct sites with no earlier connection, doubling one direction gives the overlap. -/
theorem pair_twice (ha : a ∈ G.sites) (hb : b ∈ G.sites) (hne : a ≠ b) (n : Nat)
    (hab : ∀ i < n, G.hit b i a = 0) :
    G.pairRemaining a b n + G.total n =
      G.remaining a n + G.remaining b n + 2 * G.hit b n a := by
  -- Symmetry supplies both the missing shorter-length hypothesis and equality at the current length.
  have hba : ∀ i < n, G.hit a i b = 0 :=
    fun i hi => (G.hit_symm ha hb i).symm.trans (hab i hi)
  rw [G.pair_balance ha hb hne n hab hba, ← G.hit_symm ha hb n]
  omega

end Synergetics.Vacancy.Graph
