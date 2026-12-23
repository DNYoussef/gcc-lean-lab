import Discovery.Design

/-! Sharp bounds for binary-valued positive readouts.
No integrality assumption on the gain or observations.

What is proved, in plain words. Take the first hypothesis to read 3 on a set A of positions and 1
elsewhere (`level A`), and the second to read 1 everywhere, so the ratio of the two readings is 3 on
A and 1 off A. Allow up to e shared erasures and up to t corruptions in each hypothesis's
explanation (`Collision`, from `Discovery.Faults`):
* `two_level_necessary` and `two_level_iff`: the two hypotheses can be told apart (no collision)
  exactly when BOTH ratio classes, A and its complement within the schedule s, have more than
  e + 2t members. The iff needs 0 <= eps < 1 and (1+eps)^2 < 3 (1-eps)^2, which says that a ratio
  of 3 is too far from a ratio of 1 for one gain to explain both.
* `compression_sharp` gives, for every e and t, a set A and a schedule s
  of 2 (e + 2t + 1) natural-number positions on which these signals can be
  distinguished at eps = 0. Every schedule with fewer positions collides
  for the same signals and budgets, even if it uses positions outside s.
  This makes the size bound in `Discovery.Design` (`compress_pair`) sharp.
* `distance` and `three_ratios`: for positive signals and 0 <= eps < 1, if the ratios take three
  values 3, 1 and 1/3, with r positions at each extreme and at least 2 r at the middle value, a
  collision exists exactly when the budget e + 2t reaches `distance r eps`, so `distance r eps` is
  the least deletion budget that permits a collision. It is 2 r at small noise (at least 2 r
  deletions are needed: with fewer, a middle and an extreme position survive and their ratios fit
  no common window; deleting both extremes achieves it), r at intermediate noise (ratios 3 and 1/3
  cannot be matched but either can be matched with 1), and 0 once noise is so large that all three
  ratios fit one window.

Idea of the argument. `collision_iff_trim` turns a collision into "delete at most e + 2t positions,
then be confusable". For positive signals and 0 <= eps < 1, put r_i = x i / z i and
S = (1+eps)/(1-eps). Reading i permits gains in [r_i/S, S r_i].
If no readings survive, every positive gain works. Otherwise one gain
works exactly when the largest lower endpoint is at most the smallest
upper endpoint. Equivalently, (1-eps)^2 r_i <= (1+eps)^2 r_j for every
surviving pair i, j by `ratio_iff`. For two incompatible ratio values
one must delete a whole class. Under the size assumptions of `three_ratios`,
an optimal deletion removes both extreme classes at small noise, either
extreme class at intermediate noise, and nothing at large noise.

Comparison with the literature. The deletion budget e + 2t is the one from error-and-erasure
decoding [Blaum2019] (Problem 1.1.3, Section 1.1). We did not find the threshold curve `distance`
or a size-sharpness statement for the ratio-window compression in the sources consulted. No
published proof of these statements was read, so no route comparison is made.

References
[Blaum2019] M. Blaum, "A Short Course on Error-Correcting Codes",
  arXiv:1908.09903v1, 2019. Section 1.1, Problem 1.1.3 and its solution,
  PDF pp. 5-6. https://arxiv.org/pdf/1908.09903v1 -/
noncomputable section
open Finset GK.ShapeTest
namespace Discovery
variable {ι : Type*} [DecidableEq ι] {s A B : Finset ι} {x z : ι → ℝ}
  {ε : ℝ} {e t : ℕ}

/-- The first hypothesis of a two-ratio experiment: reading 3 on positions of A and 1 elsewhere. -/
def level (A : Finset ι) (i : ι) : ℝ := if i ∈ A then 3 else 1

/-- Every level reading is positive (3 or 1), which is what `ratio_iff` needs. -/
theorem level_pos (A : Finset ι) (i : ι) : 0 < level A i := by
  unfold level
  split <;> norm_num

/-- A sharp obstruction for any subschedule of a two-ratio experiment. Fix any eps >= 0. If no
collision occurs, then each ratio class has more than e + 2t members inside the schedule s. The
contrapositive is the proof: a class of at most e + 2t members can be deleted entirely, and every
surviving reading then has a single ratio, hence is exactly proportional and confusable (an empty
surviving schedule is confusable too). -/
theorem two_level_necessary (he : 0 ≤ ε)
    (H : ¬Collision s (level A) (fun _ => 1) ε e t) :
    e+2*t < (s ∩ A).card ∧ e+2*t < (s \ A).card := by
  rw [collision_iff_trim he (fun i _ => (level_pos A i).le) (fun _ _ => zero_le_one)] at H
  constructor
  -- Suppose s meet A has at most e + 2t members. Delete it. Every survivor is outside A, where the
  -- reading is 1 = 1 * 1, so the survivors are proportional with gain 1 and a collision exists.
  · by_contra! h
    apply H
    refine ⟨_,h,proportional he (fun i _ => (level_pos A i).le) one_pos ?_⟩
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    have n : i ∉ A := fun z => b (mem_inter.mpr ⟨a,z⟩)
    simp [level,n]
  -- Suppose s minus A has at most e + 2t members. Delete it. Every survivor is in A, where the
  -- reading is 3 = 3 * 1, so the survivors are proportional with gain 3 and a collision exists.
  · by_contra! h
    apply H
    refine ⟨_,h,proportional he (fun i _ => (level_pos A i).le) (show (0:ℝ) < 3 by norm_num) ?_⟩
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    have n : i ∈ A := by_contra fun hn => b (mem_sdiff.mpr ⟨a,hn⟩)
    simp [level,n]

/-- The exact two-ratio criterion. For 0 <= eps < 1 with (1+eps)^2 < 3 (1-eps)^2 (the gap condition),
there is no collision exactly when both ratio classes inside s have more than e + 2t members. The
forward direction is `two_level_necessary`; the reverse says that if both classes outlast any
deletion, a ratio-3 position and a ratio-1 position survive, and `ratio_iff` would then force
3 (1-eps)^2 <= (1+eps)^2, against the gap condition. -/
theorem two_level_iff (he : 0 ≤ ε) (lt : ε < 1) (gap : (1+ε)^2 < 3*(1-ε)^2) :
    ¬Collision s (level A) (fun _ => 1) ε e t ↔
      e+2*t < (s ∩ A).card ∧ e+2*t < (s \ A).card := by
  refine ⟨two_level_necessary he,?_⟩
  rintro ⟨ca,cb⟩ H
  -- A collision gives a deleted set d of size at most e + 2t with s \ d confusable.
  obtain ⟨d,hd,h⟩ := (collision_iff_trim he (fun i _ => (level_pos A i).le)
    (fun _ _ => zero_le_one)).mp H
  -- Since d is smaller than both classes, it misses some i in s meet A and some j in s minus A.
  obtain ⟨i,hi⟩ := sdiff_nonempty_of_card_lt_card (hd.trans_lt ca)
  obtain ⟨j,hj⟩ := sdiff_nonempty_of_card_lt_card (hd.trans_lt cb)
  simp only [mem_sdiff,mem_inter] at hi hj
  -- The ratio window between i (ratio 3) and j (ratio 1) reads 3 (1-eps)^2 <= (1+eps)^2.
  have p := (ratio_iff he lt (fun i _ => level_pos A i) (fun _ _ => one_pos)).mp h
    i (mem_sdiff.mpr ⟨hi.1.1,hi.2⟩) j (mem_sdiff.mpr ⟨hj.1.1,hj.2⟩)
  simp only [level,if_pos hi.1.2,if_neg hj.1.2,div_one] at p
  -- This contradicts the gap condition (1+eps)^2 < 3 (1-eps)^2.
  linarith

/-- The bound in compress_pair cannot be uniformly decreased, even at
zero ordinary noise and against a constant comparison signal. Precisely, for every e and t there is a
schedule s of 2 (e + 2t + 1) natural-number positions and a set A such that
`level A` and the constant 1 do not collide on s at eps = 0. With the same
signals and budgets every schedule of smaller cardinality collides, including
those using positions outside s. -/
theorem compression_sharp (e t : ℕ) :
    ∃ s A : Finset ℕ, s.card = 2*(e+2*t+1) ∧
      ¬Collision s (level A) (fun _ => 1) 0 e t ∧
      ∀ a : Finset ℕ, a.card < s.card → Collision a (level A) (fun _ => 1) 0 e t := by
  -- Take n = e + 2t + 1 positions in each ratio class: A = {0..n-1} and s = {0..2n-1}.
  let n := e+2*t+1
  let s := range (2*n)
  let A := range n
  have sub : A ⊆ s := range_mono (by omega)
  have ha : A.card = n := card_range _
  have hs : s.card = 2*n := card_range _
  refine ⟨s,A,hs,?_,?_⟩
  -- No collision on s: both classes have exactly n > e + 2t members (eps = 0 meets the gap).
  · rw [two_level_iff le_rfl (by norm_num) (by norm_num),inter_eq_right.mpr sub,card_sdiff_of_subset sub]
    omega
  -- Any smaller schedule a collides. Otherwise both its classes have at least n members, so
  -- |a| = |a minus A| + |a meet A| >= 2n = |s|, contradicting |a| < |s|.
  · intro a h
    by_contra hn
    obtain ⟨h1,h2⟩ := two_level_necessary le_rfl hn
    have := card_sdiff_add_card_inter a A
    omega

/-- Small noise costs both mismatch classes. Intermediate noise costs one.
At and above the second threshold the entire record can collide. Here r is the size of each
extreme class (ratios 3 and 1/3) and the value is 2 r if (1+eps)^2 < 3 (1-eps)^2, else r if
(1+eps)^2 < 9 (1-eps)^2, else 0. By `three_ratios` (which needs the class-size hypotheses and
0 <= eps < 1) it is the least deletion budget that permits a collision. -/
def distance (r : ℕ) (ε : ℝ) : ℕ :=
  if (1+ε)^2 < 3*(1-ε)^2 then 2*r
  else if (1+ε)^2 < 9*(1-ε)^2 then r else 0

/-- The middle ratio is sufficiently frequent to obstruct a better attack.
The two exceptional sets represent ratios 3 and 1/3. Hypotheses: positive signals, 0 <= eps < 1, a
set u of r positions with ratio x/z = 3, a set v of r positions with ratio 1/3, all other positions
with ratio 1, and at least 4 r positions in total (so at least 2 r have the middle ratio). Then the
whole schedule collides exactly when `distance r eps` <= e + 2t. -/
theorem three_ratios [Fintype ι] {u v : Finset ι} {r : ℕ}
    (he : 0 ≤ ε) (lt : ε < 1)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (hi : ∀ i ∈ u, x i/z i = 3) (lo : ∀ i ∈ v, x i/z i = 1/3)
    (mid : ∀ i, i ∉ u → i ∉ v → x i/z i = 1)
    (hu : u.card = r) (hv : v.card = r) (size : 4*r ≤ Fintype.card ι) :
    Collision univ x z ε e t ↔ distance r ε ≤ e + 2*t := by
  -- The sets u (ratio 3) and v (ratio 1/3) are disjoint because 3 is not 1/3.
  have dis : Disjoint u v := disjoint_left.mpr (by
    intro i a b
    have eq := (hi i a).symm.trans (lo i b)
    norm_num at eq)
  -- So the extremes together have 2r members, leaving at least 2r positions with ratio 1.
  have union : (u ∪ v).card = 2*r := by
    rw [card_union_of_disjoint dis,hu,hv]; omega
  have cm : 2*r ≤ (univ \ (u ∪ v)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega
  -- Two facts used by the final linear arithmetic: (1-eps)^2 >= 0, and (1-eps)^2 <= (1+eps)^2
  -- (their difference is 4 eps >= 0).
  have M := sq_nonneg (1-ε)
  have L : (1-ε)^2 ≤ (1+ε)^2 := by nlinarith
  -- Every position has ratio 3, 1/3 or 1.
  have casesR (i : ι) : x i/z i = 3 ∨ x i/z i = 1/3 ∨ x i/z i = 1 := by
    by_cases a : i ∈ u
    · exact .inl (hi i a)
    by_cases b : i ∈ v
    · exact .inr (.inl (lo i b))
    exact .inr (.inr (mid i a b))
  -- A collision is a deletion of at most e + 2t positions leaving a confusable schedule.
  rw [collision_iff_trim he (fun i _ => (hx i).le) (fun i _ => (hz i).le)]
  unfold distance
  constructor
  -- Forward: a deletion d leaves a confusable schedule; `ratio_iff` makes every surviving pair of
  -- ratios satisfy the window inequality (1-eps)^2 r_i <= (1+eps)^2 r_j. Show d is large enough.
  · rintro ⟨d,hd,H⟩
    have T := (ratio_iff he lt (fun i _ => hx i) (fun i _ => hz i)).mp H
    split
    -- Small noise: suppose the budget is below 2r. Then d misses some extreme position i and some
    -- middle position j. The window inequality between ratio 3 (or 1/3) and ratio 1 fails.
    · rename_i strict
      by_contra! bad
      obtain ⟨i,ai⟩ := sdiff_nonempty_of_card_lt_card
        (show d.card < (u ∪ v).card by omega)
      obtain ⟨j,aj⟩ := sdiff_nonempty_of_card_lt_card ((hd.trans_lt bad).trans_le cm)
      simp only [mem_sdiff,mem_union,not_or] at aj ai
      have h1 := T i (mem_sdiff.mpr ⟨mem_univ _,ai.2⟩) j (mem_sdiff.mpr ⟨mem_univ _,aj.2⟩)
      have h2 := T j (mem_sdiff.mpr ⟨mem_univ _,aj.2⟩) i (mem_sdiff.mpr ⟨mem_univ _,ai.2⟩)
      have eq := mid j aj.1.2.1 aj.1.2.2
      rcases ai.1 with a|a
      · rw [hi i a,eq] at h1; linarith
      · rw [lo i a,eq] at h2; linarith
    · split
      -- Intermediate noise: suppose the budget is below r. Then d misses a ratio-3 position i and a
      -- ratio-1/3 position j, and the window between them would need 9 (1-eps)^2 <= (1+eps)^2.
      · rename_i strict
        by_contra! bad
        obtain ⟨i,ai⟩ := sdiff_nonempty_of_card_lt_card (show d.card < u.card by omega)
        obtain ⟨j,aj⟩ := sdiff_nonempty_of_card_lt_card (show d.card < v.card by omega)
        simp only [mem_sdiff] at ai aj
        have p := T i (mem_sdiff.mpr ⟨mem_univ _,ai.2⟩) j (mem_sdiff.mpr ⟨mem_univ _,aj.2⟩)
        rw [hi i ai.1,lo j aj.1] at p
        linarith
      -- Large noise: the claimed budget is 0 <= e + 2t, nothing to prove.
      · omega
  -- Backward: exhibit the deletion that the budget pays for, in the three noise regimes.
  · intro H
    split at H
    -- Small noise: delete both extreme classes; the survivors all have ratio 1, so are proportional.
    · refine ⟨u ∪ v,by omega,proportional he (fun i _ => (hx i).le) one_pos ?_⟩
      intro i hi'
      have ne := (mem_sdiff.mp hi').2
      rw [one_mul]
      exact (div_eq_one_iff_eq (hz i).ne').mp
        (mid i (fun a => ne (mem_union_left _ a)) (fun b => ne (mem_union_right _ b)))
    · rename_i ge
      split at H
      -- Intermediate noise: delete the ratio-3 class u. The survivors have ratios 1/3 and 1, which
      -- fit one window because 3 (1-eps)^2 <= (1+eps)^2 here.
      · refine ⟨u,by omega,(ratio_iff he lt (fun i _ => hx i) (fun i _ => hz i)).mpr ?_⟩
        intro i a j b
        have rem (k : ι) (hk : k ∈ univ \ u) : x k/z k = 1/3 ∨ x k/z k = 1 := by
          by_cases m : k ∈ v
          · exact .inl (lo k m)
          exact .inr (mid k (mem_sdiff.mp hk).2 m)
        rcases rem i a with p|p <;> rcases rem j b with q|q <;> rw [p,q] <;> linarith
      -- Large noise: delete nothing; ratios 3, 1/3 and 1 all fit one window since
      -- 9 (1-eps)^2 <= (1+eps)^2.
      · rename_i ge'
        refine ⟨∅,by simp,(ratio_iff he lt (fun i _ => hx i) (fun i _ => hz i)).mpr ?_⟩
        intro i _ j _
        rcases casesR i with p|p|p <;> rcases casesR j with q|q|q <;> rw [p,q] <;> linarith
end Discovery
