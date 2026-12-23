import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Removing a vertex from a finite undirected graph

Split each walk visiting the removed vertex at its last visit. This gives
two convolution identities. They relate the total number of remaining
walks to walks from the vertex and walks returning to it.

Why do returns matter? A walk from a site can pass through it
several times. In `walk_convolution` the part after the last visit
cannot return. For `deletion_convolution` the part before that visit
may start anywhere. Symmetric adjacency lets us reverse that part.

Compare [FuhlbruckEtAl2024], Lemma 2.4, pp. 8-9. Their equation (2)
is the rooted convolution. The expansion after (3) also explains
the factor of two in `difference`. Their hypothesis is that the
two deleted graphs are isomorphic. Here `history_iff` assumes equal
return counts through a given length. Within that range, knowing
that the two rooted counts agree at every length is equivalent to
knowing that the two deletion totals agree at every length.

For the discounted sum of losses see [BallesterEtAl2006], Definition
2 on p. 1411 and the proof of Theorem 3 on p. 1416. The identities
here concern individual lengths and require no convergence argument.

References
[FuhlbruckEtAl2024] Frank Fuhlbruck, Johannes Kobler, Oleg Verbitsky and Maksim Zhukovskii.
Gathering Information about a Graph by Counting Walks from a Single Vertex.
Preprint, version 2, 2024. arxiv:2409.03690

[BallesterEtAl2006] Coralio Ballester, Antoni Calvo-Armengol and Yves Zenou.
Who's Who in Networks. Wanted: The Key Player.
Econometrica 74, 1403-1417, 2006. doi:10.1111/j.1468-0262.2006.00709.x
-/
set_option autoImplicit false

namespace Synergetics.Vacancy

open Finset

/-- A finite vertex set with symmetric adjacency and no external neighbors. -/
structure Graph (α : Type) where
  sites : Finset α
  adj : α → Finset α
  closed : ∀ {x y}, x ∈ sites → y ∈ adj x → y ∈ sites
  symm : ∀ {x y}, x ∈ sites → y ∈ sites → (y ∈ adj x ↔ x ∈ adj y)

namespace Graph

variable {α : Type} (G : Graph α)

/-- All walks of a specified length from a vertex. -/
def paths : Nat → α → Nat
  | 0, _ => 1
  | t+1, x => ∑ y ∈ G.adj x, paths t y

/-- Count all walks of length n, allowing every starting site. -/
def total (n : Nat) : Nat := ∑ x ∈ G.sites, G.paths n x

variable [DecidableEq α]

/-- Count the walks ending at a specified vertex a. -/
def hit (a : α) : Nat → α → Nat
  | 0, x => if x = a then 1 else 0
  | t+1, x => ∑ y ∈ G.adj x, hit a t y

/-- Count walks of length n that start and end at a, including intermediate returns. -/
def returns (a : α) (n : Nat) : Nat := G.hit a n a

/-- Removing a kills any walk meeting a, including at its start or end. -/
def avoid (a : α) : Nat → α → Nat
  | 0, x => if x = a then 0 else 1
  | t+1, x => if x = a then 0 else ∑ y ∈ G.adj x, avoid a t y

/-- Count length n walks with no visit to a, summed over all starting sites. -/
def remaining (a : α) (n : Nat) : Nat := ∑ x ∈ G.sites, G.avoid a n x

/-- Walks starting at a that never revisit a after time zero. -/
def escape (a : α) : Nat → Nat
  | 0 => 1
  | t+1 => ∑ y ∈ G.adj a, G.avoid a t y

/-- Symmetric adjacency lets a neighbor sum pass from one factor to the other. -/
private theorem transfer (f g : α → Nat) :
    ∑ x ∈ G.sites, (∑ y ∈ G.adj x, f y) * g x =
    ∑ x ∈ G.sites, f x * (∑ y ∈ G.adj x, g y) := by
  -- Closure lets us replace the neighbor sum by a sum over all sites with an adjacency test.
  have sel (x : α) (hx : x ∈ G.sites) (u : α → Nat) :
      ∑ y ∈ G.adj x, u y = ∑ y ∈ G.sites, if y ∈ G.adj x then u y else 0 := by
    rw [← Finset.sum_filter]
    have e : G.sites.filter (fun y => y ∈ G.adj x) = G.adj x := by
      ext y
      exact mem_filter.trans ⟨And.right,fun h => ⟨G.closed hx h,h⟩⟩
    rw [e]
  calc
    _ = ∑ x ∈ G.sites, ∑ y ∈ G.sites, (if y ∈ G.adj x then f y else 0) * g x := by
      exact sum_congr rfl fun x hx => by rw [sel x hx, sum_mul]
    _ = _ := by
      -- Exchange the two site sums and reverse the test using symmetry.
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro y hy
      rw [sel y hy, mul_sum]
      apply sum_congr rfl
      intro x hx
      simp only [G.symm hx hy, ite_mul, mul_ite, zero_mul, mul_zero]

/-- The number of walks ending at a site equals the number starting there. -/
theorem hit_sum {a : α} (ha : a ∈ G.sites) (n : Nat) :
    ∑ x ∈ G.sites, G.hit a n x = G.paths n a := by
  -- Move one step at a time from the segment ending at a to the unrestricted segment.
  have move (j k : Nat) :
      ∑ x ∈ G.sites, G.hit a j x * G.paths k x = G.paths (k+j) a := by
    induction j generalizing k with
    | zero =>
      simp only [hit, ite_mul, one_mul, zero_mul, Nat.add_zero]
      exact sum_ite_eq_of_mem' _ _ _ ha
    | succ j ih =>
      simp only [hit]
      rw [G.transfer (G.hit a j) (G.paths k), show k + j.succ = k+1+j by omega]
      exact ih (k+1)
  -- Set the length of the second segment to zero.
  simpa only [paths, mul_one, zero_add] using move n 0

/-- A walk either avoids a or splits at its last visit, leaving a suffix of length i. -/
theorem last_visit (a : α) (n : Nat) (x : α) :
    G.paths n x = G.avoid a n x +
      ∑ i ∈ range (n+1), G.hit a (n-i) x * G.escape a i := by
  induction n generalizing x with
  | zero =>
    by_cases hx : x = a <;> simp [paths,avoid,hit,escape,hx]
  | succ n ih =>
    -- After the first step, group suffixes by the time left after their last visit.
    have e : (∑ y ∈ G.adj x, G.paths n y) = (∑ y ∈ G.adj x, G.avoid a n y) +
        ∑ i ∈ range (n+1), G.hit a (n+1-i) x * G.escape a i := by
      simp_rw [ih]
      rw [sum_add_distrib, Finset.sum_comm (s := G.adj x) (t := range (n+1))]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [← sum_mul, show n+1-i = n-i+1 by have := mem_range.mp hi; omega, hit]
    -- The last visit can also occur at the start. This is the extra term of length n+1.
    rw [paths, e, sum_range_succ _ (n+1), Nat.sub_self, hit, avoid, escape]
    by_cases hx : x = a
    · subst x; simp only [if_true, one_mul, zero_add]; exact Nat.add_comm _ _
    · simp only [hx, if_false, zero_mul, add_zero]

/-- Coefficientwise form of W = R E. -/
theorem walk_convolution (a : α) (n : Nat) :
    G.paths n a = (∑ i ∈ range n, G.returns a (n-i) * G.escape a i) + G.escape a n := by
  -- A walk starting at a cannot avoid it. A last visit at time zero leaves the whole suffix.
  have z : G.avoid a n a = 0 := by cases n <;> simp [avoid]
  rw [G.last_visit a n a, z, zero_add, sum_range_succ, Nat.sub_self, hit,
    if_pos rfl, one_mul]
  rfl

/-- The total loss after deleting a is W E. Together the two identities
give the power series formula for the loss as W squared divided by R. -/
theorem deletion_convolution {a : α} (ha : a ∈ G.sites) (n : Nat) :
    G.total n = G.remaining a n + ∑ i ∈ range (n+1), G.paths (n-i) a * G.escape a i := by
  -- Sum over every start and collect terms with the same suffix length.
  unfold total remaining
  simp_rw [G.last_visit a n]
  rw [sum_add_distrib, Finset.sum_comm (s := G.sites) (t := range (n+1))]
  congr 1
  apply sum_congr rfl
  intro i _
  -- Reverse each prefix ending at a using the equality of incoming and outgoing counts.
  rw [← sum_mul, G.hit_sum ha]

variable {a b : α}

/-- Isolate the two endpoint terms in the loss for a positive length. -/
private theorem deletion_edges (ha : a ∈ G.sites) (n : Nat) :
    G.total (n+1) = G.remaining a (n+1) +
      ((∑ i ∈ range n, G.paths (n+1-(i+1)) a * G.escape a (i+1)) +
        G.paths (n+1) a + G.escape a (n+1)) := by
  rw [G.deletion_convolution ha, sum_range_succ, sum_range_succ' _ n,
    Nat.sub_self, Nat.sub_zero, paths, escape, one_mul, mul_one]

/-- Equal earlier counts and matching returns leave just the two current endpoint contributions. -/
private theorem edge_balance (ha : a ∈ G.sites) (hb : b ∈ G.sites) (n : Nat)
    (hr : ∀ i ≤ n+1, G.returns a i = G.returns b i)
    (h : ∀ i < n+1, G.paths i a = G.paths i b ∧ G.escape a i = G.escape b i) :
    G.remaining a (n+1) + 2 * G.paths (n+1) a =
    G.remaining b (n+1) + 2 * G.paths (n+1) b ∧
    G.paths (n+1) a + G.escape b (n+1) = G.paths (n+1) b + G.escape a (n+1) := by
  -- The return convolution agrees up to the term containing the current escape count.
  have oldR :
      (∑ i ∈ range (n+1), G.returns a (n+1-i) * G.escape a i) =
      ∑ i ∈ range (n+1), G.returns b (n+1-i) * G.escape b i := by
    apply sum_congr rfl
    intro i hi
    rw [hr _ (by omega), (h i (mem_range.mp hi)).2]
  -- In the deletion convolution both lengths in each interior product are strictly earlier.
  have oldW :
      (∑ i ∈ range n, G.paths (n+1-(i+1)) a * G.escape a (i+1)) =
      ∑ i ∈ range n, G.paths (n+1-(i+1)) b * G.escape b (i+1) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [(h _ (by omega : n+1-(i+1) < n+1)).1, (h (i+1) (by omega)).2]
  -- Compare the two pairs of endpoint terms. The remaining contributions cancel.
  have xa := G.walk_convolution a (n+1)
  have xb := G.walk_convolution b (n+1)
  have ta := G.deletion_edges ha n
  have tb := G.deletion_edges hb n
  omega

/-- With matching returns, agreement of either count at each length forces all three counts to agree. -/
private theorem simultaneous (ha : a ∈ G.sites) (hb : b ∈ G.sites) (n : Nat)
    (hr : ∀ i ≤ n, G.returns a i = G.returns b i)
    (h : ∀ i ≤ n, G.paths i a = G.paths i b ∨ G.remaining a i = G.remaining b i) :
    G.paths n a = G.paths n b ∧ G.escape a n = G.escape b n ∧
      G.remaining a n = G.remaining b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      -- Length zero contributes one rooted walk and one escape at each chosen site.
      have ta := G.deletion_convolution ha 0
      have tb := G.deletion_convolution hb 0
      simp [paths,escape] at ta tb ⊢
      omega
    | succ n =>
      -- Recover the shorter rooted and escape counts together before comparing this length.
      have prev (i : Nat) (hi : i < n+1) :
          G.paths i a = G.paths i b ∧ G.escape a i = G.escape b i := by
        have r := ih i hi (fun j hj => hr j (by omega)) (fun j hj => h j (by omega))
        exact ⟨r.1,r.2.1⟩
      -- Either equality supplied at the current length now implies the other two.
      have step := G.edge_balance ha hb n hr prev
      have := h (n+1) (by omega)
      omega

/-- If the return counts coincide through a given depth, then equality
of vertex walk histories is equivalent to equality of deletion histories. -/
theorem history_iff (ha : a ∈ G.sites) (hb : b ∈ G.sites) (n : Nat)
    (hr : ∀ i ≤ n, G.returns a i = G.returns b i) :
    (∀ i ≤ n, G.paths i a = G.paths i b) ↔
    (∀ i ≤ n, G.remaining a i = G.remaining b i) := by
  -- Apply the simultaneous comparison to each prefix, choosing the available equality throughout.
  constructor
  · intro h i hi
    exact (G.simultaneous ha hb i (fun j hj => hr j (by omega))
      (fun j hj => Or.inl (h j (by omega)))).2.2
  · intro h i hi
    exact (G.simultaneous ha hb i (fun j hj => hr j (by omega))
      (fun j hj => Or.inr (h j (by omega)))).1

/-- At the first difference of the local counts the deletion totals
differ in the opposite direction by twice the amount, provided all
return counts agree through this round. -/
theorem difference (ha : a ∈ G.sites) (hb : b ∈ G.sites) (n : Nat)
    (hr : ∀ i ≤ n, G.returns a i = G.returns b i)
    (h : ∀ i < n, G.paths i a = G.paths i b) :
    G.remaining a n + 2 * G.paths n a = G.remaining b n + 2 * G.paths n b := by
  -- Separate length zero because the two endpoint terms then coincide.
  cases n with
  | zero =>
    have he := G.simultaneous ha hb 0 hr (by
      intro i hi
      have : i = 0 := by omega
      rw [this,paths,paths]
      exact .inl rfl)
    rw [he.1,he.2.2]
  | succ n =>
    -- At a positive length the shorter histories give exactly the inputs to the balance identity.
    refine (G.edge_balance ha hb n hr ?_).1
    intro i hi
    have r := G.simultaneous ha hb i (fun j hj => hr j (by omega))
      (fun j hj => Or.inl (h j (by omega)))
    exact ⟨r.1,r.2.1⟩

/-- A closed two-step walk traverses a single edge in both directions. -/
theorem returns_two (ha : a ∈ G.sites) : G.returns a 2 = G.paths 1 a := by
  simp only [returns, hit, paths]
  -- Each first step admits exactly one step back by symmetry.
  apply sum_congr rfl
  intro x hx
  apply sum_ite_eq_of_mem' _ _ (fun _ => 1)
  exact (G.symm ha (G.closed ha hx)).mp hx

end Graph
end Synergetics.Vacancy
