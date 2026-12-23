import Bridge.Dual
import Bridge.Readout

/-! An equivalence of geometry and a family of entropy experiments. The
coordinates of the column totals carry labels. The rows may be anonymous.

What this file proves, in plain words. Let `S` be a finite family of subsets `S j` of a
finite position type `I`. For this family define its entropy
`profile`: the set of pairs `(c, e)` where `c` is a vector of column totals of
some feasible weight table (each row restricted to `S j` is a probability vector)
and `e` is at most the total entropy of that table. Then:

* `envelope`: when every row is nonempty, for every price vector `x`, the
  soft-maximum reading `field S x` (the sum over rows of `log (sum of exp (x i))`)
  is the greatest value of `e + sum c i * x i` over the profile. So the profile determines the field
  (`field_of_profile`).
* `profile_iff_gram` concerns two families `P`, `Q`, each of 240 unit vectors in R^8 with
  inner products at most 1/2 between distinct labels. The profiles of their contact
  families coincide exactly when their labelled Gram matrices (tables
  of all inner products) coincide.

Idea of the argument. For a single row the soft maximum is the largest value of
`sum w i * (x i - log (w i))` over probability vectors `w` (`Bridge.Dual.maximum`),
and the total over rows can be rearranged as the sum of the row values
(`sum_rows`). That gives `envelope`. For the second claim, equal profiles give
equal fields, so equal probe readings at every price vector. Choose two strictly positive
boosts (the proof uses 1 and 1). Take four readings at the price vectors `stimulus` for
two distinct positions, with each boost applied or set to zero. Add the two single-position
readings and subtract the joint and baseline readings. This is the interaction of
`Bridge.Probes`. A row missing either position
cancels, and every row of size 56 containing both contributes the same positive
gap, so the interaction is (number of rows through both positions) times that gap,
and the table of common contacts pins down the inner products (`gram_of_panel`). The converse is
immediate: equal
Gram matrices give equal contact sets.

Comparison with the literature. When every row is nonempty, `field S x` is the support
function of `profile S` in direction `(x, 1)`. This is the supremum of a linear function
over the profile ([BoydVandenberghe2004], Examples 3.7 and 3.24, the latter on p. 92).
An empty row would make the profile empty because its weights could not sum to one.
For families with nonempty rows, `field_of_profile` proves that equal profiles give equal
fields. Only directions `(x, 1)` occur here. That the field determines a convex closed
profile for arbitrary families is not proved and not claimed (profile convexity is not shown
here). For admissible 240-vector codes, equal fields give equal probe interactions and hence equal
Gram matrices, and equal Gram matrices give equal profiles (`profile_iff_gram`). The row-wise
maximum is the variational form of the log-sum-exp conjugate pair of [BoydVandenberghe2004]
(Example 3.25, p. 93, and p. 94). See `Bridge.Dual`. Compare [WainwrightJordan2008],
Theorem 3.4(a)-(b), pp. 67-68, for the log partition formula. For nonempty rows one can take
independent choices of one position per row. Replacing a joint law by the product of its row
marginals preserves the expected column totals and cannot decrease entropy. Lean proves
`envelope` directly by adding the row maxima. The step from fields to Gram matrices uses
the contact counts and probe interactions above.

References.
[BoydVandenberghe2004] S. Boyd and L. Vandenberghe, "Convex Optimization",
Cambridge University Press, 2004, doi:10.1017/CBO9780511804441.
[WainwrightJordan2008] M. J. Wainwright and M. I. Jordan, "Graphical Models, Exponential Families,
and Variational Inference", Foundations and Trends in Machine Learning 1 (2008),
doi:10.1561/2200000001 (Theorem 3.4 read).
-/
noncomputable section
namespace Bridge.Equivalence
open Finset Real Observations.Contacts Synergetics.RationalTrig
  Synergetics.RationalTrig.Kissing Bridge.Probes Bridge.Dual Bridge.Entropy

variable {I J : Type*} [Fintype J] [Fintype I] [DecidableEq I]

/-- A weight table `w` is feasible for the row family `S` if in each row `j` the weights
on `S j` are nonnegative and add up to 1 (weights outside `S j` are ignored). -/
def feasible (S : J → Finset I) (w : J → I → ℝ) :=
  ∀ j, (∀ i ∈ S j, 0 ≤ w j i) ∧ (∑ i ∈ S j, w j i) = 1

/-- The column totals of a table: for position `i`, the sum of `w j i` over the rows `j`
whose subset contains `i`. -/
def cols (S : J → Finset I) (w : J → I → ℝ) (i : I) :=
  ∑ j, if i ∈ S j then w j i else 0

/-- The total entropy `sum eta (w j i)` of a table over all rows and their subsets, where
`eta x = -x log x`. -/
def total (S : J → Finset I) (w : J → I → ℝ) :=
  ∑ j, ∑ i ∈ S j, eta (w j i)

/-- Hypograph at each feasible vector of column totals. The unobserved
entries outside the supports are ignored, equivalently extended by zero.

The set of pairs `(c, e)` for which some feasible table has column totals `c` and total
entropy at least `e`. -/
def profile (S : J → Finset I) : Set ((I → ℝ) × ℝ) :=
  {z | ∃ w, feasible S w ∧ cols S w = z.1 ∧ z.2 ≤ total S w}

/-- The soft-maximum reading of the row family at the price vector `x`: the sum over rows
of `log (sum of exp (x i))` over the row. -/
def field (S : J → Finset I) (x : I → ℝ) := ∑ j, GK.Maslov.smoothMax 1 (S j) x

/-- The linear functional `(c, e) -> e + sum c i * x i`: entropy plus price. -/
def eval (x : I → ℝ) (z : (I → ℝ) × ℝ) := z.2 + ∑ i, z.1 i*x i

/-- For any table, entropy plus price at its column totals is the sum over rows of the
per-row score `value`. Rearrange the double sum so that each row collects its own terms. -/
theorem sum_rows (S : J → Finset I) (x : I → ℝ) (w : J → I → ℝ) :
    eval x (cols S w, total S w) = ∑ j, value (S j) x (w j) := by
  -- unfold the definitions and distribute `x i` over the column sums
  simp only [eval,cols,total,sum_mul]
  -- swap the order of summation in the price term, then merge it with the entropy term
  rw [sum_comm (f := fun i j => (if i ∈ S j then w j i else 0)*x i), ← sum_add_distrib]
  -- row by row: the sum over all `i` of the conditional term is the sum over `S j`,
  -- and entropy plus price equals `w * (x - log w)` termwise
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_add_distrib,value]
  exact sum_congr rfl fun i _ => by unfold eta; ring

/-- The data needed for this maximization are exactly the column totals
and the best feasible total row entropy at those totals.

Precisely: for nonempty rows and every price vector `x`, `field S x` is the greatest value
of `eval x` on `profile S`. It is attained by taking each row at its Gibbs weights, and no
profile point beats it since entropy plus price is bounded row by row (`Bridge.Dual.maximum`). -/
theorem envelope (S : J → Finset I) (ne : ∀ j, (S j).Nonempty) (x : I → ℝ) :
    IsGreatest (eval x '' profile S) (field S x) := by
  constructor
  -- attained: choose for each row a maximising probability vector (`maximum`), assemble
  -- them into a table; its column totals paired with its total entropy form a profile
  -- point whose `eval` is `field`
  · have h (j : J) : ∃ w : I → ℝ, (∀ i ∈ S j, 0 ≤ w i) ∧ (∑ i ∈ S j, w i) = 1 ∧
        value (S j) x w = GK.Maslov.smoothMax 1 (S j) x := (maximum (ne j) x).1
    choose w hw m v using h
    refine ⟨(cols S w, total S w),⟨w,fun j => ⟨hw j,m j⟩,rfl,le_rfl⟩,?_⟩
    simp only [sum_rows,v,field]
  -- upper bound: for a profile point `(c, y)` from a feasible table `w` with `y <= total`,
  -- `eval` is at most its value at `(cols, total)`, which is the sum of row scores
  -- (`sum_rows`), each at most the row soft maximum (`maximum`)
  · rintro _ ⟨⟨c,y⟩,⟨w,ok,rfl,le⟩,rfl⟩
    calc
      _ ≤ eval x (cols S w,total S w) := add_le_add_left le _
      _ = _ := sum_rows S x w
      _ ≤ _ := sum_le_sum fun j _ =>
        (maximum (ne j) x).2 ⟨w j,(ok j).1,(ok j).2,rfl⟩

/-- If two row families (with nonempty rows) have the same entropy profile, they have the
same field at every price vector: both fields are the greatest value of `eval x` on the
same set, and a greatest element is unique. -/
theorem field_of_profile (S T : J → Finset I) (sn : ∀ j, (S j).Nonempty)
    (tn : ∀ j, (T j).Nonempty) (he : profile S = profile T) (x : I → ℝ) :
    field S x = field T x := by
  have a := envelope S sn x
  rw [he] at a
  exact a.unique (envelope T tn x)

variable (P Q : I → Fin 8 → ℝ) (pu : ∀ i, q (P i) = 1) (qu : ∀ i, q (Q i) = 1)
    (ps : ∀ i j, i ≠ j → P i ⬝ᵥ P j ≤ 1/2)
    (qs : ∀ i j, i ≠ j → Q i ⬝ᵥ Q j ≤ 1/2) (size : Fintype.card I = 240)

include pu qu ps qs size

/-- If two admissible 240-vector codes `P`, `Q` have the same two-position interaction at
some strengths `a, b > 0` for every pair of distinct positions, they have the same Gram
matrix. By `interaction_eq` the interaction is (common contacts) times `gap 56 a b`, and the
gap is positive (`gap_pos`), so it can be cancelled; the table of common contacts then
determines the inner product. -/
theorem gram_of_panel {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (same : ∀ i j, i ≠ j →
      interaction (neighbors P) i j a b = interaction (neighbors Q) i j a b) :
    ∀ i j, P i ⬝ᵥ P j = Q i ⬝ᵥ Q j := by
  intro i j
  -- diagonal: both entries are 1 (unit vectors)
  by_cases pair : i = j
  · subst j
    exact (pu i).trans (qu i).symm
  -- off the diagonal: rewrite both interactions as (shared count) * gap, with every row of
  -- size 56 (`optimal_distribution`)
  have z := same i j pair
  rw [interaction_eq (neighbors P) (d := 56) (fun r => (optimal_distribution P pu ps size r).2.2.2) i j ha.le hb.le,
      interaction_eq (neighbors Q) (d := 56) (fun r => (optimal_distribution Q qu qs size r).2.2.2) i j ha.le hb.le,
      Geometry.shared_contact, Geometry.shared_contact] at z
  -- the gap is positive, so the real equality cancels to equality of the counts
  have pos := gap_pos (by norm_num : (0:ℝ) < (↑(56 : ℕ):ℝ)) ha hb
  have cnt : common P i j = common Q i j := Nat.cast_injective (R := ℝ)
    (mul_right_cancel₀ pos.ne' z)
  -- the count takes the values 0, 1, 12, 27 exactly at inner products -1, -1/2, 0, 1/2
  -- (`table`); equal counts leave only matching rows, other pairings are contradictions
  rcases table P pu ps size i j pair with h|h|h|h <;>
    rcases table Q qu qs size i j pair with k|k|k|k <;>
    first | exact h.1.trans k.1.symm | (rw [h.2,k.2] at cnt; contradiction)

/-- Equality of the best feasible entropy profiles is equivalent to equality
of the entire labelled Gram matrix, across any two admissible configurations.

Here `P`, `Q` are unit-vector families in R^8 with inner products of distinct members at
most 1/2 and 240 members each (the hypotheses `pu`, `qu`, `ps`, `qs`, `size`). The profiles
are those of their contact families `neighbors P`, `neighbors Q`. -/
theorem profile_iff_gram :
    profile (neighbors P) = profile (neighbors Q) ↔
      ∀ i j, P i ⬝ᵥ P j = Q i ⬝ᵥ Q j := by
  constructor
  · intro h
    -- each contact row has 56 members, so is nonempty
    have sn (i : I) : (neighbors P i).Nonempty := card_pos.mp (by
      have e : (neighbors P i).card = 56 := (optimal_distribution P pu ps size i).2.2.2
      omega)
    have tn (i : I) : (neighbors Q i).Nonempty := card_pos.mp (by
      have e : (neighbors Q i).card = 56 := (optimal_distribution Q qu qs size i).2.2.2
      omega)
    -- equal profiles give equal fields, in particular at the stimulus price vector, so
    -- every probe reading `read` agrees
    have m (i j : I) (a b : ℝ) :
        Probes.read (neighbors P) i j a b = Probes.read (neighbors Q) i j a b :=
      field_of_profile _ _ sn tn h (stimulus i j a b)
    -- the interaction is a combination of four readings, so it agrees; take strengths 1, 1
    -- and apply `gram_of_panel`
    apply gram_of_panel P Q pu qu ps qs size one_pos one_pos
    intro i j _
    simp only [interaction,m]
  -- converse: equal Gram matrices give equal contact sets, hence equal profiles
  · intro g
    have eq : neighbors P = neighbors Q := by
      funext i
      ext j
      simp [neighbors,g]
    rw [eq]

end Bridge.Equivalence
