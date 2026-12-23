import Synergetics.WalkCertificate
import Synergetics.WalkHistory
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Algebraic.Basic

/-!
# A scalar with a self-loop weight

Adding a self-loop of weight b makes the round-t count a polynomial in b.
Its coefficients encode all the unweighted counts up to t. For fixed t, the number of candidate
weights needed to separate distinct profiles is at most quadratic in the number of representatives.
This conclusion leaves the original zero-weight case open.

A step can stay at its site with weight b. In `coeff_profile`,
the coefficient of degree i counts choices of i pauses and
an ordinary walk in the remaining steps. See [BostanEtAl2022],
p. 8, Lemmas 2.9 and 2.11, for the confined walk transform.

At positive scale m the first round admitting a nonnegative
integer weight that classifies every site by one score is the
integer part of three halves of m. The bound in `sharp` charges
at most t minus one bad weights to each pair of representatives
in a positive round t. The leading terms cancel, then
[MathlibRoots2026], line 79, bounds the remaining roots.

Weights larger than 13 to the power t also work at the threshold.
An exact weight transcendental over the integers preserves all
prefix information at every round. `zero_weight_iff` returns to
the single unweighted count and does not settle that test.

References
[BostanEtAl2022] Alin Bostan, Jordan Tirrell, Bruce W. Westbury and Yi Zhang.
On some combinatorial sequences associated to invariant theory.
Preprint, version 2, 2022. arxiv:2110.13753

[MathlibRoots2026] The mathlib community.
Mathlib, Algebra/Polynomial/Roots.lean.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.
-/

set_option autoImplicit false

namespace Synergetics.FCC.Weighted

open Polynomial

/-- Retain b times the previous value and add the ordinary neighbor sum. -/
def count {R : Type*} [Semiring R] (m : ℕ) (b : R) : ℕ → Point → R
  | 0, p => if Inside m p then 1 else 0
  | t+1, p => if Inside m p then
      b * count m b t p + ∑ d ∈ moves.toFinset, count m b t (shift p d)
    else 0

/-- A zero loop weight removes all pauses and recovers the ordinary count. -/
theorem count_zero (m t : ℕ) (p : Point) : count m (0 : ℕ) t p = walks m t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [count, walks, ih, zero_mul, zero_add, List.sum_toFinset _ moves_distinct]

/-- The self-loop polynomial of one site. -/
noncomputable def profile (m t : ℕ) (p : Point) : ℤ[X] := count m X t p

/-- Evaluating at a natural weight gives its weighted count as an integer. -/
theorem eval_profile (m t b : ℕ) (p : Point) :
    (profile m t p).eval (b : ℤ) = ((count m b t p : ℕ) : ℤ) := by
  unfold profile
  induction t generalizing p with
  | zero => by_cases h : Inside m p <;> simp [count,h]
  | succ t ih =>
    by_cases h : Inside m p
    · simp only [count, if_pos h, eval_add, eval_mul, eval_X, eval_finset_sum, ih,
        Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    · simp [count,h]

/-- Evaluation in any commutative ring respects the counting recurrence. -/
theorem aeval_profile {R : Type*} [CommRing R] (m t : ℕ) (b : R) (p : Point) :
    aeval b (profile m t p) = count m b t p := by
  unfold profile
  induction t generalizing p with
  | zero => by_cases h : Inside m p <;> simp [count,h]
  | succ t ih =>
    by_cases h : Inside m p
    · simp only [count, if_pos h, map_add, map_mul, aeval_X, map_sum, ih]
    · simp [count,h]

/-- Write the integer count from an inside site as a sum over the distinct moves. -/
private theorem walk_cast (m n : ℕ) (p : Point) (hp : Inside m p) :
    (walks m (n+1) p : ℤ) = ∑ d ∈ moves.toFinset, (walks m n (shift p d) : ℤ) := by
  rw [walks, if_pos hp, ← List.sum_toFinset _ moves_distinct, Nat.cast_sum]

/-- Choosing which i out of t steps stay at the current vertex contributes
the binomial factor. -/
theorem coeff_profile (m t i : ℕ) (p : Point) :
    (profile m t p).coeff i = (t.choose i : ℤ) * (walks m (t-i) p : ℤ) := by
  unfold profile
  -- Induct over the rounds, keeping the requested coefficient and starting site free.
  induction t generalizing i p with
  | zero =>
    cases i with
    | zero => by_cases h : Inside m p <;> simp [count,walks,h]
    | succ i =>
      have hz : 0 < i+1 := by omega
      by_cases h : Inside m p <;> simp [count,h,Nat.choose_eq_zero_of_lt hz,coeff_one]
  | succ t ih =>
    by_cases hp : Inside m p
    -- Split off the loop term before summing the contributions of the twelve moves.
    · rw [count, if_pos hp, coeff_add, finset_sum_coeff]
      cases i with
      | zero =>
        simp only [coeff_X_mul_zero, ih, Nat.choose_zero_right, Nat.sub_zero,
          Nat.cast_one, one_mul, zero_add, walk_cast _ t p hp]
      | succ i =>
        simp only [coeff_X_mul, ih, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ,
          Nat.cast_add, add_mul]
        rw [← Finset.mul_sum]
        by_cases hi : i+1 ≤ t
        · rw [show t-i = t-(i+1)+1 by omega, walk_cast _ _ _ hp]
        · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
    · rw [count, if_neg hp, coeff_zero]
      have hz : walks m (t+1-i) p = 0 := by
        cases t+1-i <;> rw [walks, if_neg hp]
      rw [hz, Nat.cast_zero, mul_zero]

/-- Two polynomials agree exactly when every ordinary count through the cutoff agrees. -/
theorem profile_eq_iff {m t : ℕ} {p q : Point} :
    profile m t p = profile m t q ↔ ∀ i ≤ t, walks m i p = walks m i q := by
  constructor
  · intro h i hi
    have e := congrArg (fun f : ℤ[X] => f.coeff (t-i)) h
    change (profile m t p).coeff (t-i) = (profile m t q).coeff (t-i) at e
    -- Read the coefficient indexed by the complementary number of pauses.
    rw [coeff_profile, coeff_profile, show t-(t-i) = i by omega] at e
    have hn : (t.choose (t-i) : ℤ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (Nat.sub_le t i))
    exact Int.natCast_inj.mp (mul_left_cancel₀ hn e)
  · intro h
    ext i
    rw [coeff_profile, coeff_profile, h _ (Nat.sub_le t i)]

/-- One exact transcendental weight works simultaneously for every site
and every scale. This is a statement about exact arithmetic. -/
theorem transcendental_iff_history {R : Type*} [CommRing R] {b : R}
    (hb : Transcendental ℤ b) (m t : ℕ) (p q : Point) :
    count m b t p = count m b t q ↔ ∀ i ≤ t, walks m i p = walks m i q := by
  rw [← aeval_profile, ← aeval_profile, ← profile_eq_iff]
  exact (transcendental_iff_injective.mp hb).eq_iff

/-- The leading coefficients of the two profiles agree since the initial labels are equal. -/
theorem degree_sub_bound {m : ℕ} {p q : Point} (hp : Inside m p) (hq : Inside m q)
    (t : ℕ) : (profile m t p - profile m t q).natDegree ≤ t - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_sub, coeff_profile, coeff_profile]
  -- At the top degree both sites have the same length-zero count.
  have e : t-i = 0 := by omega
  simp only [e,walks,if_pos hp,if_pos hq,sub_self]

/-- Nonnegative integer weights at which distinct profiles give the same count for this pair. -/
noncomputable def pairBad (m t : ℕ) (p q : Point) : Finset ℕ :=
  (((profile m t p - profile m t q).roots.toFinset).filter (fun z => 0 ≤ z)).image Int.toNat

/-- A bad weight gives equal evaluated counts for two distinct polynomials. -/
theorem mem_pairBad {m t b : ℕ} {p q : Point} :
    b ∈ pairBad m t p q ↔
      profile m t p ≠ profile m t q ∧ count m b t p = count m b t q := by
  unfold pairBad
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hz
    have he := Multiset.mem_toFinset.mp hr
    -- A recorded root must come from a nonzero polynomial difference.
    have hne : profile m t p - profile m t q ≠ 0 := by
      intro h
      rw [h,roots_zero] at he
      simp at he
    refine ⟨sub_ne_zero.mp hne, ?_⟩
    have h := (mem_roots hne).mp he
    rw [IsRoot, eval_sub] at h
    have eq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hn
    apply Int.natCast_inj.mp
    rw [← eval_profile, ← eval_profile, eq]
    exact sub_eq_zero.mp h
  · rintro ⟨hne, he⟩
    refine ⟨b,Finset.mem_filter.mpr ⟨?_,Nat.cast_nonneg _⟩,Int.toNat_natCast b⟩
    rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne), IsRoot, eval_sub,
      eval_profile, eval_profile, he, sub_self]

/-- The size of one pair's bad set is bounded by the degree after leading cancellation. -/
theorem card_pairBad {m : ℕ} {p q : Point} (hp : Inside m p) (hq : Inside m q)
    (t : ℕ) : (pairBad m t p q).card ≤ t-1 := by
  unfold pairBad
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
    (Multiset.toFinset_card_le _ |>.trans ((card_roots' _).trans (degree_sub_bound hp hq t))))

/-- Exchanging the sites preserves a bad weight. -/
private theorem pair_symm {m t b : ℕ} {p q : Point} (h : b ∈ pairBad m t p q) :
    b ∈ pairBad m t q p := by
  obtain ⟨hn, he⟩ := mem_pairBad.mp h
  exact mem_pairBad.mpr ⟨Ne.symm hn,he.symm⟩

/-- Collect possible collisions over unordered pairs of keys. -/
noncomputable def badList (m t : ℕ) : List Key → Finset ℕ
  | [] => ∅
  | k::ks => (ks.toFinset.biUnion fun j => pairBad m t (point k) (point j)) ∪ badList m t ks

/-- Every bad weight for two keys in the list belongs to its combined set. -/
private theorem pair_subset {m t b : ℕ} {p q : Key} {l : List Key}
    (hp : p ∈ l) (hq : q ∈ l) (h : b ∈ pairBad m t (point p) (point q)) :
    b ∈ badList m t l := by
  -- Split according to whether the head of the list contains either key.
  induction l with
  | nil => simp at hp
  | cons k l ih =>
    rw [badList, Finset.mem_union]
    rcases List.mem_cons.mp hp with rfl|hp' <;> rcases List.mem_cons.mp hq with rfl|hq'
    · exact False.elim ((mem_pairBad.mp h).1 rfl)
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq', h⟩)
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr hp', pair_symm h⟩)
    · exact Or.inr (ih hp' hq')

/-- Sum the pair bound over unordered pairs of positions in a canonical list. -/
private theorem card_badList {m : ℕ} (t : ℕ) (l : List Key)
    (h : ∀ k ∈ l, Canonical m k) :
    (badList m t l).card ≤ l.length.choose 2 * (t-1) := by
  induction l with
  | nil => simp [badList]
  | cons k l ih =>
    have hk := point_valid (h k List.mem_cons_self)
    have hl : ∀ j ∈ l, Canonical m j := fun j hj => h j (List.mem_cons_of_mem _ hj)
    -- Count the new pairs involving the head and then use the bound on the tail.
    rw [badList, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, add_mul]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (ih hl))
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (t-1) ?_).trans ?_
    · intro j hj
      exact card_pairBad hk (point_valid (hl j (List.mem_toFinset.mp hj))) t
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (List.toFinset_card_le l)

/-- The set of nonnegative integer weights yielding a spurious equality
for at least one pair of canonical representatives. -/
noncomputable def exceptions (m t : ℕ) : Finset ℕ := badList m t (reps m)

/-- The full representative list gives the claimed bound on exceptional weights. -/
theorem card_exceptions (m t : ℕ) :
    (exceptions m t).card ≤ (reps m).length.choose 2 * (t-1) :=
  card_badList t _ (fun _ hk => (mem_reps _ _).mp hk)

/-- Equal keys give identical polynomials at every round. -/
theorem profile_of_key {p q : Point} (m t : ℕ) (h : key p = key q) :
    profile m t p = profile m t q :=
  profile_eq_iff.mpr (fun i _ => orbit_invariant m i h)

/-- Equal polynomials have equal counts at any natural weight. -/
theorem count_of_profile {m t : ℕ} {p q : Point}
    (h : profile m t p = profile m t q) (b : ℕ) :
    count m b t p = count m b t q := by
  apply Int.natCast_inj.mp
  rw [← eval_profile, ← eval_profile, h]

/-- Outside the exceptional set, one integer after t rounds carries exactly
the same site-equivalence information as the full unweighted history. -/
theorem count_iff_history {m t b : ℕ} (hb : b ∉ exceptions m t)
    {p q : Point} (hp : Inside m p) (hq : Inside m q) :
    count m b t p = count m b t q ↔ ∀ i ≤ t, walks m i p = walks m i q := by
  rw [← profile_eq_iff]
  refine ⟨fun h => ?_, fun e => count_of_profile e b⟩
  by_contra hn
  -- Replace both sites by representatives from the canonical list.
  have lp := (key_valid m p).mpr hp
  have lq := (key_valid m q).mpr hq
  apply hb
  apply pair_subset ((mem_reps _ _).mpr lp) ((mem_reps _ _).mpr lq)
  apply mem_pairBad.mpr
  have ep := profile_of_key m t (key_point lp)
  have eq := profile_of_key m t (key_point lq)
  exact ⟨by rwa [ep,eq], (count_of_profile ep b).trans (h.trans (count_of_profile eq b).symm)⟩

/-- Try every weight from zero through the number of pairs of representatives times
the predecessor of t, inclusive. The predecessor of zero is zero. -/
theorem exists_nonexceptional (m t : ℕ) :
    ∃ b ≤ (reps m).length.choose 2 * (t-1), b ∉ exceptions m t := by
  let n := (reps m).length.choose 2 * (t-1)
  -- An interval with one extra candidate cannot lie entirely in the exceptional set.
  have hs : ¬Finset.range (n+1) ⊆ exceptions m t := by
    intro h
    have hc := (Finset.card_le_card h).trans (card_exceptions _ _)
    rw [Finset.card_range] at hc
    exact Nat.not_succ_le_self n hc
  obtain ⟨b,hb,he⟩ := Finset.not_subset.mp hs
  exact ⟨b,Nat.le_of_lt_succ (Finset.mem_range.mp hb),he⟩

/-- Outside the exceptional set, history separation gives classification by one weighted count. -/
theorem separates_of_history {m t b : ℕ}
    (h : ∀ p q : Point, Inside m p → Inside m q →
      (∀ i ≤ t, walks m i p = walks m i q) → key p = key q)
    (hb : b ∉ exceptions m t) {p q : Point} (hp : Inside m p) (hq : Inside m q) :
    count m b t p = count m b t q ↔ key p = key q :=
  ⟨fun e => h p q hp hq ((count_iff_history hb hp hq).mp e),
   fun e => count_of_profile (profile_of_key m t e) b⟩

/-- If histories through round t separate keys, one nonnegative integer weight works for all
sites at this scale and round. For fixed t the candidate count grows at most quadratically in
the number of representatives. -/
theorem exists_separating_weight {m t : ℕ}
    (h : ∀ p q : Point, Inside m p → Inside m q →
      (∀ i ≤ t, walks m i p = walks m i q) → key p = key q) :
    ∃ b ≤ (reps m).length.choose 2 * (t-1), ∀ p q : Point, Inside m p → Inside m q →
      (count m b t p = count m b t q ↔ key p = key q) := by
  obtain ⟨b,lim,hb⟩ := exists_nonexceptional m t
  exact ⟨b, lim, fun _ _ hp hq => separates_of_history h hb hp hq⟩

/-- Earliest disagreement gives the exact degree and thus a sharper
pairwise bound on the number of exceptional weights. -/
theorem degree_first {m t s : ℕ} {p q : Point}
    (hs : s ≤ t) (early : ∀ i < s, walks m i p = walks m i q)
    (hne : walks m s p ≠ walks m s q) :
    (profile m t p - profile m t q).natDegree = t-s := by
  -- The first differing history entry gives the highest nonzero coefficient.
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_sub, coeff_profile, coeff_profile]
    by_cases hl : t < i
    · simp [Nat.choose_eq_zero_of_lt hl]
    rw [early _ (by omega : t-i < s), sub_self]
  · rw [coeff_sub, coeff_profile, coeff_profile, show t-(t-s) = s by omega]
    have hn : (t.choose (t-s) : ℤ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (Nat.sub_le t s))
    exact sub_ne_zero.mpr (fun e => hne (Int.natCast_inj.mp (mul_left_cancel₀ hn e)))

/-- Every binomially weighted history entry is at most thirteen to the power of the round. -/
private theorem digit_bound (m t i : ℕ) (p : Point) :
    t.choose i * walks m (t-i) p ≤ 13^t := by
  by_cases ht : t < i
  · simp [Nat.choose_eq_zero_of_lt ht]
  apply (Nat.mul_le_mul_left _ (walks_le m (t-i) p)).trans
  -- Bound one term by the entire binomial expansion of thirteen to the power t.
  have h : (1:ℕ)^i * 12^(t-i) * (t.choose i) ≤ (1+12:ℕ)^t := by
    rw [add_pow]
    exact Finset.single_le_sum (f := fun j => (1:ℕ)^j * 12^(t-j) * t.choose j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : i < t+1))
  rw [one_pow, one_mul, mul_comm] at h
  exact h

/-- At a nonzero integer root, the first possibly nonzero coefficient is divisible by that root. -/
private theorem root_divides {b : ℤ} {f : ℤ[X]} (hb : b ≠ 0)
    (hf : f.IsRoot b) (i : ℕ) (hsmall : ∀ j < i, f.coeff j = 0) :
    b ∣ f.coeff i := by
  -- The lower terms vanish and each higher term contains at least one more factor of the root.
  have h : b^(i+1) ∣ f.coeff i * b^i := by
    apply dvd_term_of_isRoot_of_dvd_terms i hf
    intro j hj
    by_cases hl : j < i
    · rw [hsmall j hl, zero_mul]
      exact dvd_zero _
    exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega : i+1 ≤ j)) _
  obtain ⟨k,hk⟩ := h
  refine ⟨k,mul_left_cancel₀ (pow_ne_zero i hb) ?_⟩
  rw [pow_succ,mul_assoc,mul_comm (f.coeff i)] at hk
  exact hk

/-- Explicit alternative requiring no search. Above 13^t each binomially
weighted history entry fits into a single base-b digit. -/
theorem large_weight_iff_history {m t b : ℕ} (hb : 13^t < b) (p q : Point) :
    count m b t p = count m b t q ↔ ∀ i ≤ t, walks m i p = walks m i q := by
  rw [← profile_eq_iff]
  refine ⟨fun h => ?_,fun he => count_of_profile he b⟩
  let f := profile m t p - profile m t q
  -- Equality of weighted counts makes the evaluation point a root of the difference.
  have hr : f.IsRoot (b : ℤ) := by
    unfold f
    rw [IsRoot,eval_sub,eval_profile,eval_profile,h,sub_self]
  have hv : (b : ℤ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hb)
  suffices hz : ∀ i, f.coeff i = 0 by
    exact sub_eq_zero.mp (Polynomial.ext (fun i => (hz i).trans (coeff_zero _).symm))
  intro i
  -- Recover coefficients from low to high by divisibility and the strict digit bound.
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (root_divides hv hr i ih)
    unfold f
    rw [Int.natAbs_natCast,coeff_sub,coeff_profile,coeff_profile,← Nat.cast_mul,← Nat.cast_mul]
    have hp := digit_bound m t i p
    have hq := digit_bound m t i q
    omega

/-- A single local score classifies all sites of the crystal. -/
def Classifies {R : Type*} [Semiring R] (m t : ℕ) (b : R) : Prop :=
  ∀ p q : Point, Inside m p → Inside m q →
    (count m b t p = count m b t q ↔ key p = key q)

/-- No choice of a nonnegative integer self-loop weight beats the
unweighted history lower bound. -/
theorem no_earlier {m t : ℕ} (hm : 0 < m) (ht : t < depth m) (b : ℕ) :
    ¬Classifies m t b := by
  obtain ⟨p,q,hp,hq,hne,h⟩ := history_lower_bound hm ht
  exact fun hc => hne ((hc p q hp hq).mp (count_of_profile (profile_eq_iff.mpr h) b))

/-- The least round admitting a scalar self-loop solution, including
the finite bound on the weight search, is exactly floor(3m/2). -/
theorem sharp {m : ℕ} (hm : 0 < m) (t : ℕ) :
    (∃ b ≤ (reps m).length.choose 2 * (t-1), Classifies m t b) ↔ depth m ≤ t := by
  -- Earlier collisions persist at every weight. At sufficient depth choose a nonexceptional one.
  constructor
  · rintro ⟨b,_,hb⟩
    exact Nat.le_of_not_lt (fun h => no_earlier hm h b hb)
  · intro ht
    exact exists_separating_weight ((history_sharp hm t).mpr ht)

/-- At positive scale and the target depth every nonexceptional natural weight works. -/
theorem classifies_at_depth {m b : ℕ} (hm : 0 < m) (hb : b ∉ exceptions m (depth m)) :
    Classifies m (depth m) b :=
  fun _ _ hp hq => separates_of_history (history_separates hm) hb hp hq

/-- A deterministic choice without searching the candidate range. -/
theorem explicit_weight {m : ℕ} (hm : 0 < m) :
    Classifies m (depth m) (13^(depth m)+1 : ℕ) :=
  fun p q hp hq =>
    (large_weight_iff_history (Nat.lt_succ_self _) p q).trans (history_iff_key hm hp hq)

/-- For exact transcendental weights the sharp threshold at each positive scale
agrees with the one for complete histories. -/
theorem transcendental_sharp {R : Type*} [CommRing R] {b : R}
    (hb : Transcendental ℤ b) {m : ℕ} (hm : 0 < m) (t : ℕ) :
    Classifies m t b ↔ depth m ≤ t := by
  rw [← history_sharp hm t]
  constructor
  · exact fun h p q hp hq e =>
      (h p q hp hq).mp ((transcendental_iff_history hb _ _ _ _).mpr e)
  · intro h p q hp hq
    exact (transcendental_iff_history hb _ _ _ _).trans
      ⟨h p q hp hq, fun e i _ => orbit_invariant _ _ e⟩

/-- This particular weight is exactly the original scalar problem. -/
theorem zero_weight_iff (m t : ℕ) :
    Classifies m t (0 : ℕ) ↔ Separates m t := by
  simp only [Classifies, count_zero, Separates]
  exact ⟨fun h p q hp hq => (h p q hp hq).mp,
    fun h p q hp hq => ⟨h p q hp hq,orbit_invariant m t⟩⟩

end Synergetics.FCC.Weighted
