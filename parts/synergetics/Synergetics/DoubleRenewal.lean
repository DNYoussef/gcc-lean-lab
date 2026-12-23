import Synergetics.VacancyDouble

/-!
# Two vacancies and the walks connecting their sites

Split each walk hitting a removed vertex at the last time it visits either
removed vertex. The two possible last vertices give two escape sequences.
For matched endpoint data, a first difference in the cross counts gives
twice the same difference in the surviving totals. This works even when
shorter connecting walks exist. There is no distance restriction.

In a finite graph with symmetric adjacency, compare two pairs
of distinct sites. Suppose corresponding endpoints have matching
rooted totals and return counts through length n. Then the lists
of surviving totals agree through n exactly when the counts of
walks between the sites agree through n.

Compare one deletion in [FuhlbruckEtAl2024], Lemma 2.4, and group
deletion in [SunEtAl2021], Lemma 3 (16) and Appendix B (35).
The latter treats discounted walks on loopless networks and
splits at first entry. Here `pair_last_visit` splits at the other
end. The finite sums allow loops and require no discount.
`pair_combined_difference` also handles a change in rooted totals
at the current length.

References
[SunEtAl2021] Yang Sun, Wei Zhao and Junjie Zhou.
Structural Interventions in Networks.
Preprint, version 2, 2021. arxiv:2101.12420

[FuhlbruckEtAl2024] Frank Fuhlbruck, Johannes Kobler, Oleg Verbitsky and Maksim Zhukovskii.
Gathering Information about a Graph by Counting Walks from a Single Vertex.
Preprint, version 2, 2024. arxiv:2409.03690
-/
set_option autoImplicit false

namespace Synergetics.Vacancy.Graph
open Finset

variable {α : Type} [DecidableEq α] (G : Graph α) {a b c d : α}

/-- Start at a and avoid both a and b at all strictly positive times. -/
def pairEscape (a b : α) : Nat → Nat
  | 0 => 1
  | t+1 => ∑ y ∈ G.adj a, G.pairAvoid a b t y

/-- The order of the two forbidden sites does not affect survival. -/
theorem pairAvoid_swap (a b : α) (n : Nat) (x : α) :
    G.pairAvoid a b n x = G.pairAvoid b a n x := by
  induction n generalizing x with
  | zero => simp only [pairAvoid,or_comm]
  | succ n ih => simp only [pairAvoid,or_comm,ih]

/-- Contributions from the two possible choices for the last visit. -/
theorem pair_last_visit (hab : a ≠ b) (n : Nat) (x : α) :
    G.paths n x = G.pairAvoid a b n x +
      ∑ i ∈ range (n+1), (G.hit a (n-i) x * G.pairEscape a b i +
        G.hit b (n-i) x * G.pairEscape b a i) := by
  -- Induct on length with the start free.
  induction n generalizing x with
  | zero =>
    by_cases ha : x = a
    · subst x; simp [paths,pairAvoid,hit,pairEscape,hab]
    by_cases hb : x = b <;> simp [paths,pairAvoid,hit,pairEscape,ha,hb,hab.symm]
  | succ n ih =>
    -- Extend the shorter decomposition by summing over the first neighbor.
    have step : (∑ y ∈ G.adj x, G.paths n y) = (∑ y ∈ G.adj x, G.pairAvoid a b n y) +
        ∑ i ∈ range (n+1), (G.hit a (n+1-i) x * G.pairEscape a b i +
          G.hit b (n+1-i) x * G.pairEscape b a i) := by
      simp_rw [ih]
      rw [sum_add_distrib, Finset.sum_comm (s := G.adj x) (t := range (n+1))]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [sum_add_distrib, ← sum_mul, ← sum_mul,
        show n+1-i = n-i+1 by have := mem_range.mp hi; omega, hit, hit]
    -- Separate walks whose last visit to the pair occurs at the start.
    rw [paths,step,sum_range_succ _ (n+1),Nat.sub_self,hit,hit,pairAvoid,pairEscape,pairEscape]
    by_cases ha : x = a
    · subst x
      simp only [if_true,true_or,if_neg hab,one_mul,zero_mul,add_zero,zero_add]
      exact Nat.add_comm _ _
    by_cases hb : x = b
    · subst x
      simp only [if_true,or_true,if_neg ha,one_mul,zero_mul,zero_add]
      simp_rw [G.pairAvoid_swap a b]
      exact Nat.add_comm _ _
    simp only [ha,hb,or_self,if_false,zero_mul,add_zero]

/-- At a removed vertex the constant cross term vanishes. The remaining
terms give a triangular recursion for the two escape sequences. -/
theorem pair_walk_convolution (hab : a ≠ b) (n : Nat) :
    G.paths n a =
      (∑ i ∈ range n, (G.returns a (n-i) * G.pairEscape a b i +
        G.hit b (n-i) a * G.pairEscape b a i)) + G.pairEscape a b n := by
  have z : G.pairAvoid a b n a = 0 := by cases n <;> simp [pairAvoid]
  rw [G.pair_last_visit hab n a,z,zero_add,sum_range_succ,Nat.sub_self,
    hit,hit,if_pos rfl,if_neg hab,one_mul,zero_mul,add_zero]
  rfl

/-- Summing over all starting sites and reversing the initial segments
yields the global loss in terms of rooted counts and escapes. -/
theorem pair_deletion_convolution (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    (hab : a ≠ b) (n : Nat) :
    G.total n = G.pairRemaining a b n +
      ∑ i ∈ range (n+1), (G.paths (n-i) a * G.pairEscape a b i +
        G.paths (n-i) b * G.pairEscape b a i) := by
  -- Sum over starts and reverse the walks ending at each forbidden site.
  unfold total pairRemaining
  simp_rw [G.pair_last_visit hab n]
  rw [sum_add_distrib,Finset.sum_comm (s := G.sites) (t := range (n+1))]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_add_distrib,← sum_mul,← sum_mul,G.hit_sum ha,G.hit_sum hb]

/-- Data local to one endpoint through the indicated horizon. -/
def EndpointMatch (a c : α) (n : Nat) : Prop :=
  (∀ i ≤ n, G.paths i a = G.paths i c) ∧
  (∀ i ≤ n, G.returns a i = G.returns c i)

/-- Keep the rooted and return equalities at a shorter cutoff. -/
private theorem restrict_match {j n : Nat} (e : G.EndpointMatch a c n) (h : j ≤ n) :
    G.EndpointMatch a c j :=
  ⟨fun i hi => e.1 i (hi.trans h), fun i hi => e.2 i (hi.trans h)⟩

/-- Cancel equal earlier contributions and retain the current hit and escape terms. -/
private theorem pair_escape_step (hab : a ≠ b) (hcd : c ≠ d) (n : Nat)
    (hac : ∀ i ≤ n, G.returns a i = G.returns c i)
    (prev : ∀ i < n, G.hit b i a = G.hit d i c)
    (old : ∀ i < n, G.pairEscape a b i = G.pairEscape c d i ∧
      G.pairEscape b a i = G.pairEscape d c i) :
    G.pairEscape a b n + G.hit b n a + G.paths n c =
    G.pairEscape c d n + G.hit d n c + G.paths n a := by
  cases n with
  | zero => simp [pairEscape,hit,hab,hcd,paths]
  | succ n =>
    -- The terms of positive escape length below the new cutoff agree.
    have shared :
        (∑ i ∈ range n, (G.returns a (n+1-(i+1)) * G.pairEscape a b (i+1) +
          G.hit b (n+1-(i+1)) a * G.pairEscape b a (i+1))) =
        ∑ i ∈ range n, (G.returns c (n+1-(i+1)) * G.pairEscape c d (i+1) +
          G.hit d (n+1-(i+1)) c * G.pairEscape d c (i+1)) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      obtain ⟨e₁,e₂⟩ := old (i+1) (by omega)
      rw [e₁,e₂,hac _ (by omega),prev _ (by omega)]
    -- Keep the current cross count and the current escape count in each recursion.
    have u := G.pair_walk_convolution hab (n+1)
    have v := G.pair_walk_convolution hcd (n+1)
    rw [sum_range_succ',Nat.sub_zero,pairEscape,pairEscape,mul_one,mul_one,shared,
      hac (n+1) le_rfl] at u
    rw [sum_range_succ',Nat.sub_zero,pairEscape,pairEscape,mul_one,mul_one] at v
    omega

/-- Both escape coefficients absorb the same opposite correction when the
number of walks joining the two removed vertices first changes. -/
theorem pair_escape_balance (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    (hc : c ∈ G.sites) (hd : d ∈ G.sites) (hab : a ≠ b) (hcd : c ≠ d)
    (n : Nat) (hac : G.EndpointMatch a c n) (hbd : G.EndpointMatch b d n)
    (prev : ∀ i < n, G.hit b i a = G.hit d i c) :
    G.pairEscape a b n + G.hit b n a = G.pairEscape c d n + G.hit d n c ∧
    G.pairEscape b a n + G.hit b n a = G.pairEscape d c n + G.hit d n c := by
  -- Recover the shorter escape sequences together by strong induction.
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have old (i : Nat) (hi : i < n) :
        G.pairEscape a b i = G.pairEscape c d i ∧
        G.pairEscape b a i = G.pairEscape d c i := by
      obtain ⟨u,v⟩ := ih i hi (G.restrict_match hac hi.le) (G.restrict_match hbd hi.le)
        (fun j hj => prev j (hj.trans hi))
      rw [prev i hi] at u v
      exact ⟨Nat.add_right_cancel u,Nat.add_right_cancel v⟩
    -- Reverse the connecting walks for the other orientation.
    have back (i : Nat) (hi : i < n) : G.hit a i b = G.hit c i d := by
      rw [← G.hit_symm ha hb,← G.hit_symm hc hd,prev i hi]
    have u := G.pair_escape_step hab hcd n hac.2 prev old
    have v := G.pair_escape_step hab.symm hcd.symm n hbd.2 back fun i hi => (old i hi).symm
    rw [hac.1 n le_rfl] at u
    rw [hbd.1 n le_rfl,← G.hit_symm ha hb,← G.hit_symm hc hd] at v
    exact ⟨Nat.add_right_cancel u,Nat.add_right_cancel v⟩

/-- Simultaneous changes in cross counts and the two rooted counts at the
first affected round. Only returns must agree through the current round. -/
theorem pair_combined_difference (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    (hc : c ∈ G.sites) (hd : d ∈ G.sites) (hab : a ≠ b) (hcd : c ≠ d)
    (n : Nat) (ra : ∀ i ≤ n, G.returns a i = G.returns c i)
    (rb : ∀ i ≤ n, G.returns b i = G.returns d i)
    (pa : ∀ i < n, G.paths i a = G.paths i c)
    (pb : ∀ i < n, G.paths i b = G.paths i d)
    (prev : ∀ i < n, G.hit b i a = G.hit d i c) :
    G.pairRemaining a b n + 2*(G.paths n a + G.paths n b + G.hit d n c) =
    G.pairRemaining c d n + 2*(G.paths n c + G.paths n d + G.hit b n a) := by
  -- The shorter data force agreement of the earlier escapes.
  have old (i : Nat) (h : i < n) :
      G.pairEscape a b i = G.pairEscape c d i ∧
      G.pairEscape b a i = G.pairEscape d c i := by
    obtain ⟨u,v⟩ := G.pair_escape_balance ha hb hc hd hab hcd i
      ⟨fun j hj => pa j (by omega),fun j hj => ra j (by omega)⟩
      ⟨fun j hj => pb j (by omega),fun j hj => rb j (by omega)⟩
      (fun j hj => prev j (hj.trans h))
    rw [prev i h] at u v
    exact ⟨Nat.add_right_cancel u,Nat.add_right_cancel v⟩
  have back (i : Nat) (hi : i < n) : G.hit a i b = G.hit c i d := by
    rw [← G.hit_symm ha hb,← G.hit_symm hc hd,prev i hi]
  -- Leave the current endpoint totals free in both orientations.
  have ea := G.pair_escape_step hab hcd n ra prev old
  have eb := G.pair_escape_step hab.symm hcd.symm n rb back fun i hi => (old i hi).symm
  rw [← G.hit_symm ha hb,← G.hit_symm hc hd] at eb
  -- Compare the two decompositions of the same total.
  have u := G.pair_deletion_convolution ha hb hab n
  have v := G.pair_deletion_convolution hc hd hcd n
  rw [sum_range_succ,Nat.sub_self,paths,paths,one_mul,one_mul] at u
  rw [sum_range_succ,Nat.sub_self,paths,paths,one_mul,one_mul] at v
  cases n with
  | zero =>
    simp only [sum_range_zero,pairEscape,paths,hit,if_neg hab,if_neg hcd] at u v ⊢
    omega
  | succ n =>
    -- Only the ends of the sums can contribute to the difference.
    have shared :
        (∑ i ∈ range n, (G.paths (n+1-(i+1)) a * G.pairEscape a b (i+1) +
          G.paths (n+1-(i+1)) b * G.pairEscape b a (i+1))) =
        ∑ i ∈ range n, (G.paths (n+1-(i+1)) c * G.pairEscape c d (i+1) +
          G.paths (n+1-(i+1)) d * G.pairEscape d c (i+1)) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      obtain ⟨e₁,e₂⟩ := old (i+1) (by omega)
      rw [e₁,e₂,pa _ (by omega),pb _ (by omega)]
    rw [sum_range_succ',Nat.sub_zero,pairEscape,pairEscape,mul_one,mul_one,shared] at u
    rw [sum_range_succ',Nat.sub_zero,pairEscape,pairEscape,mul_one,mul_one] at v
    omega

/-- Match the rooted and return counts at corresponding endpoints through length n.
If the cross counts agree at shorter lengths, the difference of the surviving totals at n
is twice the difference of the cross counts at n, in the same order. -/
theorem pair_first_difference (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    (hc : c ∈ G.sites) (hd : d ∈ G.sites) (hab : a ≠ b) (hcd : c ≠ d)
    (n : Nat) (hac : G.EndpointMatch a c n) (hbd : G.EndpointMatch b d n)
    (prev : ∀ i < n, G.hit b i a = G.hit d i c) :
    G.pairRemaining a b n + 2 * G.hit d n c =
    G.pairRemaining c d n + 2 * G.hit b n a := by
  have bal := G.pair_combined_difference ha hb hc hd hab hcd n hac.2 hbd.2
    (fun i hi => hac.1 i hi.le) (fun i hi => hbd.1 i hi.le) prev
  rw [hac.1 n le_rfl,hbd.1 n le_rfl] at bal
  omega

/-- At matched endpoints, a global equality test after two deletions is
equivalent to the test on intact walks connecting the two vacancies. -/
theorem pair_history_iff_hit (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    (hc : c ∈ G.sites) (hd : d ∈ G.sites) (hab : a ≠ b) (hcd : c ≠ d)
    (n : Nat) (hac : G.EndpointMatch a c n) (hbd : G.EndpointMatch b d n) :
    (∀ i ≤ n, G.pairRemaining a b i = G.pairRemaining c d i) ↔
    (∀ i ≤ n, G.hit b i a = G.hit d i c) := by
  -- Restrict the balance to any earlier round.
  have balance (i : Nat) (hi : i ≤ n) :=
    G.pair_first_difference ha hb hc hd hab hcd i (G.restrict_match hac hi)
      (G.restrict_match hbd hi)
  constructor
  · intro h i hi
    -- Recover connecting counts one round at a time.
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have r := balance i hi (fun j hj => ih j hj (hj.le.trans hi))
      rw [h i hi] at r
      omega
  · intro h i hi
    have r := balance i hi (fun j hj => h j (hj.le.trans hi))
    rw [h i hi] at r
    exact Nat.add_right_cancel r

end Synergetics.Vacancy.Graph

namespace Synergetics.Vacancy
open Synergetics.FCC

variable {m : Nat} {a b c d : FCC.Point}

/-- FCC symmetry supplies both the rooted paths and the closed walks. -/
theorem endpoint_match_of_key (ha : Inside m a) (hc : Inside m c)
    (hac : key a = key c) (n : Nat) : (crystal m).EndpointMatch a c n := by
  have rel := sameOrbit_of_key m hac
  constructor
  · intro i _
    rw [paths_walks ha,paths_walks hc,rel.walk_eq ha i]
  · intro i _
    -- A site symmetry also matches the repeated pair used for returns.
    have same : PairOrbit m a a c c := by
      obtain ⟨f,g,h₁,h₂,h₃,_⟩ := rel
      exact ⟨f,g,h₁,h₂,Or.inl ⟨h₃,h₃⟩⟩
    have eq := same.hit ha ha i
    unfold Graph.returns
    omega

/-- A pair of matched FCC endpoint classes reduces to cross walks alone. -/
theorem pair_history_iff_hit (ha : Inside m a) (hb : Inside m b)
    (hc : Inside m c) (hd : Inside m d) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : key a = key c) (hbd : key b = key d) (n : Nat) :
    (∀ i ≤ n, deletedPair m a b i = deletedPair m c d i) ↔
    (∀ i ≤ n, (crystal m).hit b i a = (crystal m).hit d i c) :=
  (crystal m).pair_history_iff_hit ((mem_crystal ..).mpr ha) ((mem_crystal ..).mpr hb)
    ((mem_crystal ..).mpr hc) ((mem_crystal ..).mpr hd) hab hcd n
    (endpoint_match_of_key ha hc hac n) (endpoint_match_of_key hb hd hbd n)

/-- FCC version of the exact first-difference identity. -/
theorem pair_first_difference (ha : Inside m a) (hb : Inside m b)
    (hc : Inside m c) (hd : Inside m d) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : key a = key c) (hbd : key b = key d) (n : Nat)
    (prev : ∀ i < n, (crystal m).hit b i a = (crystal m).hit d i c) :
    deletedPair m a b n + 2 * (crystal m).hit d n c =
    deletedPair m c d n + 2 * (crystal m).hit b n a :=
  (crystal m).pair_first_difference ((mem_crystal ..).mpr ha) ((mem_crystal ..).mpr hb)
    ((mem_crystal ..).mpr hc) ((mem_crystal ..).mpr hd) hab hcd n
    (endpoint_match_of_key ha hc hac n) (endpoint_match_of_key hb hd hbd n) prev

end Synergetics.Vacancy
