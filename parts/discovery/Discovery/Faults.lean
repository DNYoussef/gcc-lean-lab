import GKResearchLab.ShapeTest
import Mathlib.Data.Finset.Card

/-! Exact adversarial decoding with an unknown, constant positive gain.
The two competing explanations may use different sets of corrupted readings.
A missing reading has a single position shared by both explanations.

What is proved, in plain words. A schedule is a finite set s of reading positions. Two hypotheses
x and z assign a nonnegative expected value to every position. A received record y is explained by
x when, at every position that is not discarded, y is within relative error eps of x (that is,
|y i - x i| <= eps * x i). It is explained by z when y is within relative error eps of c * z, for
an unknown gain c > 0. A `Collision` is a single record y that both hypotheses can explain, where
* up to e positions may be missing (erased): neither hypothesis has to explain them, and both
  hypotheses agree on which positions are missing;
* the x-explanation may ignore a further set B of at most t positions (corrupted for x), and the
  z-explanation may ignore its own, possibly different, set C of at most t positions.
For eps >= 0 and signals nonnegative on s, the main theorem `collision_iff_trim` says a collision
exists exactly when one can delete a single set d of at most e + 2t positions so that the remaining
positions are `Confusable` (from
`GKResearchLab.ShapeTest`: no budget, one gain c, one record y). Further results: `copies_iff`
(with more than e + 2t copies of every position, a budgeted collision is the same as unbudgeted
confusability of the original), `same_support` (below
relative error 1, a confusable pair has the same zero pattern) and `proportional` (exactly
proportional signals are confusable).

Idea of the argument. The union of E, B and C has at most e + t + t = e + 2t positions, even when
the three sets overlap. Conversely `split_budget` cuts any set of at most e + 2t positions into three
pieces that fit the budgets e, t, t. To build one record from a confusable witness (c, y) on the
surviving positions: on B copy the scaled reading c * z, which z still checks; on C (outside B) copy
x, which x still checks; elsewhere keep y.

Comparison with the literature. The counting e + 2t is the usual one for decoding with erasures and
errors: a code of minimum distance d corrects e erasures together with t errors when e + 2t < d,
[Blaum2019] (Problem 1.1.3 and its solution, Section 1.1; the solution bounds the distance between
two codewords that explain one received word by the erasures plus the two error sets). The same
sufficient condition, with the bound charged differently, is proved for subspace codes in
[KoetterKschischang2007]: they show 2(t + rho) < D suffices, by the triangle inequality for the
subspace metric (Theorem 2, Section 3.3). The forward
implication here is the union bound of the Blaum solution (erased positions once, each hypothesis's
error positions once). The converse constructs a shared real-valued record, and the setting differs:
relative error with an unknown gain, where the two hypotheses play the role of two codewords. We
did not find this exact two-sided statement for relative error with unknown gain in the sources
consulted. Both sources state only sufficiency in the discrete setting.

References
[Blaum2019] M. Blaum, "A Short Course on Error-Correcting Codes", arXiv:1908.09903, 2019.
[KoetterKschischang2007] R. Koetter, F. R. Kschischang, "Coding for Errors and Erasures in Random
  Network Coding", arXiv:cs/0703061, 2007. -/
noncomputable section
open Finset GK.ShapeTest
namespace Discovery
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {x z : ι → ℝ} {ε : ℝ}
  {e t : ℕ}

/-- There exists a single received record y which both hypotheses can explain. At every position of
s outside the common erased set E (at most e positions), y is within relative error eps of x unless
the position is in B (at most t positions), and within relative error eps of c * z, for one gain
c > 0, unless the position is in C (at most t positions). -/
def Collision (s : Finset ι) (x z : ι → ℝ) (ε : ℝ) (e t : ℕ) : Prop :=
  ∃ E B C : Finset ι, E.card ≤ e ∧ B.card ≤ t ∧ C.card ≤ t ∧
    ∃ c : ℝ, 0 < c ∧ ∃ y : ι → ℝ,
      (∀ i ∈ s, i ∉ E → i ∉ B → |y i - x i| ≤ ε * x i) ∧
      (∀ i ∈ s, i ∉ E → i ∉ C → |y i - c * z i| ≤ ε * (c * z i))

/-- A set d of at most e + 2t positions can be cut into three pieces E, B, C of sizes at most e, t, t
that together cover d. Take E to contain min(e, |d|) positions of d, then B to contain
min(t, |d minus E|) of the remaining positions, and let C be the rest. The remainder C has size
max(0, |d| - e - t), which is at most t because |d| <= e + 2t. -/
theorem split_budget {d : Finset ι} (hd : d.card ≤ e + 2*t) :
    ∃ E B C : Finset ι, E.card ≤ e ∧ B.card ≤ t ∧ C.card ≤ t ∧
      ∀ i ∈ d, i ∈ E ∨ i ∈ B ∨ i ∈ C := by
  -- Choose E inside d with min(e, |d|) elements, then B inside d \ E with min(t, |d \ E|) elements.
  obtain ⟨E, hE, he⟩ := exists_subset_card_eq (min_le_right e d.card)
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (min_le_right t (d \ E).card)
  -- Let C be what is left, (d \ E) \ B. Its size is at most max(0, |d| - e - t) <= t by the counts.
  refine ⟨E,B,(d \ E) \ B, by omega, by omega, ?_, ?_⟩
  · have a := card_sdiff_of_subset hE
    have b := card_sdiff_of_subset hB
    omega
  -- Every position of d is in E, else in B, else in the remainder: case analysis on membership.
  · intro i hi
    by_cases u : i ∈ E
    · exact Or.inl u
    by_cases v : i ∈ B
    · exact Or.inr (.inl v)
    exact .inr (.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,u⟩,v⟩))

/-- Collisions are exactly "discard at most e + 2t positions, then be confusable". This holds for
nonnegative signals and any eps >= 0 (so exact zero signals are allowed, even when eps >= 1). The
left side is the budgeted record problem; the right side has no budget, one gain and one record. -/
theorem collision_iff_trim (he : 0 ≤ ε) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    Collision s x z ε e t ↔
      ∃ d : Finset ι, d.card ≤ e + 2*t ∧ Confusable (s \ d) x z ε := by
  constructor
  -- Forward: take d to be E union B union C. On s \ d, none of the three exceptions applies, so
  -- the same gain c and record y witness confusability. Its size is at most e + t + t.
  · rintro ⟨E,B,C,hE,hB,hC,c,hc,y,u,v⟩
    refine ⟨E ∪ (B ∪ C), ?_, c,hc,y,?_⟩
    · have := card_union_le E (B ∪ C)
      have := card_union_le B C
      omega
    · intro i hi
      simp only [mem_sdiff, mem_union, not_or] at hi
      exact ⟨u i hi.1 hi.2.1 hi.2.2.1, v i hi.1 hi.2.1 hi.2.2.2⟩
  -- Backward: use `split_budget` to cover d by E, B and C within their respective budgets.
  · rintro ⟨d,hd,c,hc,y,hy⟩
    obtain ⟨E,B,C,hE,hB,hC,cover⟩ := split_budget hd
    -- New record: on B, copy c * z so the z-explanation can be exact there. On C outside B, copy x
    -- so the x-explanation can be exact there. Elsewhere keep y.
    refine ⟨E,B,C,hE,hB,hC,c,hc,
      fun i => if i ∈ B then c*z i else if i ∈ C then x i else y i, ?_, ?_⟩
    -- Check the x-explanation at a position outside E and B.
    · intro i hi a b
      simp only [if_neg b]
      by_cases u : i ∈ C
      -- In C the record equals x i, so the error is 0, and 0 <= eps * x i since eps, x i >= 0.
      · rw [if_pos u, sub_self, abs_zero]
        exact mul_nonneg he (hx i hi)
      -- Outside E, B, C the position lies in s \ d (the cover says d is inside E, B, C), so the
      -- original witness applies.
      rw [if_neg u]
      exact (hy i (mem_sdiff.mpr ⟨hi, fun h =>
        ((cover i h).resolve_left a).elim b u⟩)).1
    -- Check the z-explanation at a position outside E and C, by the mirror-image argument.
    · intro i hi a u
      simp only [if_neg u]
      by_cases b : i ∈ B
      -- In B the record equals c * z i, so the error is 0, and 0 <= eps * (c * z i) as c, z i >= 0.
      · rw [if_pos b, sub_self, abs_zero]
        exact mul_nonneg he (mul_nonneg hc.le (hz i hi))
      rw [if_neg b]
      exact (hy i (mem_sdiff.mpr ⟨hi, fun h =>
        ((cover i h).resolve_left a).elim b u⟩)).2

omit [DecidableEq ι] in
/-- If x equals c * z at every position (c > 0) then the two are confusable: take the record y = x,
which is exact for x, and equals c * z, which is exact for z. Needs eps >= 0 and x >= 0 so that the
allowed error eps * x is nonnegative. -/
theorem proportional (he : 0 ≤ ε) (hx : ∀ i ∈ s, 0 ≤ x i)
    {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, x i = c*z i) : Confusable s x z ε := by
  refine ⟨c,hc,x,fun i hi => ?_⟩
  -- Both errors are zero because x i = c * z i, and zero is at most eps * x i.
  rw [← h i hi, sub_self, abs_zero]
  exact ⟨mul_nonneg he (hx i hi),mul_nonneg he (hx i hi)⟩
omit [DecidableEq ι] in
/-- Pure relative error below one preserves the zero pattern. In detail, for nonnegative signals
and eps < 1, if x and z are confusable on s then at every position of s, x i = 0 exactly when
z i = 0. -/
theorem same_support (he : ε < 1) (hx : ∀ i ∈ s, 0 ≤ x i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (H : Confusable s x z ε) {i : ι} (hi : i ∈ s) : x i = 0 ↔ z i = 0 := by
  obtain ⟨c,hc,y,hy⟩ := H
  obtain ⟨p,q⟩ := hy i hi
  rw [abs_le] at p q
  constructor
  -- If x i = 0 the first bound forces y i = 0. If z i were positive, the second bound would give
  -- c * z i <= eps * c * z i < c * z i (as eps < 1), a contradiction.
  · intro h
    by_contra hn
    have pos := mul_pos hc (lt_of_le_of_ne (hz i hi) (Ne.symm hn))
    have lt := mul_lt_of_lt_one_left pos he
    rw [h, mul_zero] at p
    linarith
  -- If z i = 0 the second bound forces y i = 0. If x i were positive, the first bound would give
  -- x i <= eps * x i < x i, a contradiction.
  · intro h
    by_contra hn
    have pos := lt_of_le_of_ne (hx i hi) (Ne.symm hn)
    have lt := mul_lt_of_lt_one_left pos he
    rw [h, mul_zero, mul_zero] at q
    linarith

/-- If there are more copies than the deletion budget, every coordinate
has an intact copy and conversely the original witness lifts to all copies. Precisely: take n > e + 2t
copies of each position of s (the product s x Fin n, with the same values on every copy). Then a
budgeted collision on the copied schedule exists exactly when x and z are confusable on s with no
deletions at all (so a budget that could help on the original schedule no longer helps). -/
theorem copies_iff {n : ℕ} (hn : e + 2*t < n)
    (he : 0 ≤ ε) (hx : ∀ i ∈ s, 0 ≤ x i) (hz : ∀ i ∈ s, 0 ≤ z i) :
    Collision (s ×ˢ (univ : Finset (Fin n))) (fun i => x i.1) (fun i => z i.1) ε e t ↔
      Confusable s x z ε := by
  -- Reduce the collision to "delete at most e + 2t copies, then be confusable".
  rw [collision_iff_trim he (fun i hi => hx _ (mem_product.mp hi).1)
    (fun i hi => hz _ (mem_product.mp hi).1)]
  constructor
  -- Forward: the deleted set d has at most e + 2t < n elements, so its image under the copy index
  -- misses some copy j. Column j is entirely intact, and restricting the witness to it gives
  -- confusability on s.
  · rintro ⟨d,hd,c,hc,y,hy⟩
    have small := card_image_le (f := Prod.snd) (s := d)
    obtain ⟨j,hj⟩ := sdiff_nonempty_of_card_lt_card
      (show (d.image Prod.snd).card < (univ : Finset (Fin n)).card from by
        rw [card_univ,Fintype.card_fin]; omega)
    refine ⟨c,hc,fun i => y (i,j),fun i hi => hy (i,j) ?_⟩
    exact mem_sdiff.mpr ⟨mem_product.mpr ⟨hi,mem_univ _⟩,
      fun h => (mem_sdiff.mp hj).2 (mem_image.mpr ⟨(i,j),h,rfl⟩)⟩
  -- Backward: delete nothing; the record on copy (i, j) is the record on i.
  · rintro ⟨c,hc,y,hy⟩
    exact ⟨∅, by simp, c,hc,fun i => y i.1,fun i hi =>
      hy _ (mem_product.mp (mem_sdiff.mp hi).1).1⟩
end Discovery
