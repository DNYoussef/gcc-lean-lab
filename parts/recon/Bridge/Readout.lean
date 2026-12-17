import Bridge.Geometry

/-! Exact reduction from four contact readings to one raw reading per pair.
`Bridge.Resolution` gives the noise threshold when the error budget is applied to the calibrated
score: the baseline minus the raw reading, divided by `log t`. -/
/-!
What this file proves, in plain words. Take 240 unit vectors in R^8 with inner product at
most 1/2 between distinct vectors. A single nonnegative boost `a` at `i` gives the raw
reading `240 * log 56 + 56 * (log (56+a) - log 56)` of the contact sets (`single`): all 240
contact sets have size 56, and exactly 56 of them contain `i`. For `t > 1` put `a = 56*t`
and `b = 56*(t^2-1)`. The raw reading with both boosts is `R(a,0) + R(0,b) - R(0,0) - common
p i j * log t` (`double`). The first three terms form a baseline that does not depend on the
pair. Subtracting the raw reading from that baseline and dividing by `log t` gives the
common-contact count. On pairs of distinct indices, equal raw readings are equivalent to
equal inner products (`single_query_iff`). The scores of such pairs are exactly `0`, `log
t`, `12 log t` and `27 log t`, and each occurs (`score_range`).

Idea of the argument. A row `k` has 56 members and reads `log 56`, or `log (56+a)` when the
marked position `i` is in it, which happens for the 56 vectors `k` at inner product 1/2
with `i`. Summing over the 240 rows gives `single`. The interaction of `Bridge.Geometry`
is `R(a,0) + R(0,b) - R(a,b) - R(0,0)` and equals `common * log t`; solving for `R(a,b)`
gives `double`.

Route compared with the literature. No published proof of the one-reading reduction was
read.
-/
noncomputable section
namespace Bridge.Readout
open Probes Geometry Observations.Contacts Observations.Noise Synergetics.RationalTrig
  Synergetics.RationalTrig.Kissing Finset Real
variable {I : Type*} [DecidableEq I] [Fintype I] (p : I → Fin 8 → ℝ)
  (unit : ∀ i, q (p i) = 1) (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2)
  (size : Fintype.card I = 240)

include unit sep size

/-- For `a >= 0`, with a boost `a` at `i` and none at `j`, the raw reading of the 240 contact sets is
`240 * log 56 + 56 * (log (56+a) - log 56)`. Each row `k` has 56 members, so it reads `log 56`, or
`log (56+a)` if `i` is in it, i.e. if `p i . p k = 1/2`; exactly 56 indices `k` have that
(`optimal_distribution`). -/
theorem single (i j : I) {a : ℝ} (ha : 0 ≤ a) :
    read (neighbors p) i j a 0 =
      240 * log 56 + 56 * (log (56+a) - log 56) := by
  have z (k : I) : readRow (neighbors p k) i j a 0 =
      log 56 + (if p i ⬝ᵥ p k = 1/2 then log (56+a) - log 56 else 0) := by
    -- every contact set has 56 elements
    have r : (neighbors p k).card = 56 := (optimal_distribution p unit sep size k).2.2.2
    -- evaluate the row with `readRow_eq` (strength `b = 0` at `j`)
    rw [readRow_eq _ _ _ ha le_rfl,r]
    -- `i` is in the contact set of `k` iff `p i . p k = 1/2` (symmetry of the dot product)
    have hi : i ∈ neighbors p k ↔ p i ⬝ᵥ p k = 1/2 := by
      simp [neighbors, dotProduct_comm (p i) (p k)]
    -- the second boost is zero, so both branches of the `j` indicator are zero and only the `i` boost
    -- can affect the row
    simp only [hi,ite_self,add_zero]
    -- split on whether `i` is in the row: in the contact case the two copies of `log 56` cancel on the
    -- right; in the other case both sides reduce to `log 56`
    split_ifs <;> norm_num
  -- exactly 56 vectors have inner product 1/2 with `i`
  have u := (optimal_distribution p unit sep size i).2.2.2
  -- state that count as the size of a filtered set
  unfold Kissing.multiplicity at u
  -- sum the row formula over all 240 rows: the constant part gives `240 * log 56`, the
  -- correction is counted 56 times
  simp only [Probes.read,z,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,u,card_univ,size]
  norm_num

/-- For `t > 1`, with boosts `56*t` at `i` and `56*(t^2-1)` at `j`, the raw reading is `240 log 56 + 56
(log (56+56t) - log 56) + 56 (log (56+56(t^2-1)) - log 56) - common * log t`. It follows from
`contact_score`, which gives the second difference `R(a,0) + R(0,b) - R(a,b) - R(0,0) = common * log
t`, with the one-strength readings from `single` and `R(0,0) = 240 log 56`. -/
theorem double (i j : I) {t : ℝ} (ht : 1 < t) :
    read (neighbors p) i j (56*t) (56*(t^2-1)) =
      240 * log 56 + 56 * (log (56+56*t) - log 56) +
      56 * (log (56+56*(t^2-1)) - log 56) - (common p i j : ℝ) * log t := by
  have z := contact_score p unit sep size i j ht
  -- the strength at `j` is nonnegative since `t > 1` (`t^2 > 1`)
  have u : 0 ≤ 56*(t^2-1) := by nlinarith
  -- the reading with strength only at `j` equals the one with strength only at `i` and the roles
  -- swapped: row by row, the indicator terms are the same after swapping `i` and `j`
  have r : read (neighbors p) i j 0 (56*(t^2-1)) =
      read (neighbors p) j i (56*(t^2-1)) 0 := by
    apply sum_congr rfl
    intro k _
    rw [readRow_eq _ _ _ le_rfl u,readRow_eq _ _ _ u le_rfl]
    simp only [ite_self, add_zero]
  -- substitute `single` for the two single-boost readings and, with `a = 0`, for the zero-boost
  -- baseline
  rw [score,interaction,r,single p unit sep size i j (by linarith),
    single p unit sep size j i u,single p unit sep size i j le_rfl] at z
  rw [add_zero] at z
  -- rearrange the equality to solve for `R(a,b)`, treating `common * log t` as a single term
  linarith only [z]

/-- For distinct `i, j` and distinct `k, l` and `t > 1`, one raw reading per pair suffices: the
readings at `(i, j)` and `(k, l)` are equal iff the inner products `p i . p j` and `p k . p l`
are equal. By `double` a reading is a baseline, the same for every pair, minus
`common * log t`, so equal readings mean equal scores, which is `recover_gram`. -/
theorem single_query_iff (i j k l : I) (ne : i ≠ j) (ne' : k ≠ l) {t : ℝ} (ht : 1 < t) :
    read (neighbors p) i j (56*t) (56*(t^2-1)) =
    read (neighbors p) k l (56*t) (56*(t^2-1)) ↔
    p i ⬝ᵥ p j = p k ⬝ᵥ p l := by
  -- write both readings by `double`, and the equal inner products as equal scores (`recover_gram`)
  rw [double p unit sep size i j ht, double p unit sep size k l ht,
    ← recover_gram p unit sep size i j k l ne ne' ht,
    contact_score p unit sep size i j ht, contact_score p unit sep size k l ht]
  -- with the same baseline `B`, the two raw readings are `B - s1` and `B - s2`; they agree exactly
  -- when `s1 = s2`, by cancelling `B`
  constructor <;> intro h <;> linarith

/-- For `t > 1`, the value `y` is the score of some pair of distinct vectors iff
`y` is one of `0`, `log t`, `12 log t`, `27 log t`. Only these four occur, since the score is
`common * log t` with `common` in `{0, 1, 12, 27}` (`table`). Each occurs: a vector `i` has
vectors `j` at each inner product `-1`, `-1/2`, `0`, `1/2` (all four multiplicities are
positive, `optimal_distribution`). -/
theorem score_range {t : ℝ} (ht : 1 < t) (y : ℝ) :
    (∃ i j, i ≠ j ∧ score p i j t = y) ↔
    y = 0 ∨ y = log t ∨ y = 12*log t ∨ y = 27*log t := by
  constructor
  -- if a pair has score `y`, use `contact_score` and the four rows of `table`
  · rintro ⟨i,j,h,rfl⟩
    rw [contact_score p unit sep size i j ht]
    rcases table p unit sep size i j h with a|a|a|a <;> norm_num [a.2]
  -- the index set is nonempty (it has 240 members); fix a vector `i`
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨ha,hb,hc,hd⟩ := optimal_distribution p unit sep size i
  -- positive multiplicity gives a vector `j` with inner product `x` with `i`; since `x < 1` and
  -- `p i . p i = 1`, this `j` is distinct from `i`
  have find (x : ℝ) (hx : x < 1) (hx' : 0 < Kissing.multiplicity p i x) :
      ∃ j, i ≠ j ∧ p i ⬝ᵥ p j = x := by
    obtain ⟨j,hj⟩ := card_pos.mp hx'
    have qj := (mem_filter.mp hj).2
    refine ⟨j,?_,qj⟩
    rintro rfl
    have z : p i ⬝ᵥ p i = 1 := unit i
    linarith
  -- with such a `j`, the score is `tally x * log t`, where `tally` is the common count for that inner product
  have H (x : ℝ) (hx : x < 1) (hx' : 0 < Kissing.multiplicity p i x) :
      ∃ i j, i ≠ j ∧ score p i j t = Discovery.Code240.tally x * log t := by
    obtain ⟨j,ne,jx⟩ := find x hx hx'
    refine ⟨i,j,ne,?_⟩
    rw [contact_score p unit sep size i j ht, ← jx]
    rcases table p unit sep size i j ne with a|a|a|a <;>
      norm_num [a.1,a.2, Discovery.Code240.tally]
  -- choose the inner products -1, -1/2, 0, 1/2 for the scores 0, `log t`, `12 log t`, `27 log t`
  -- respectively; each occurs because its multiplicity is positive
  rintro (rfl|rfl|rfl|rfl)
  · have zz := H (-1) (by norm_num) (by omega)
    norm_num [Discovery.Code240.tally] at zz
    exact zz
  · have zz := H (-1/2) (by norm_num) (by omega)
    norm_num [Discovery.Code240.tally] at zz
    exact zz
  · have zz := H 0 (by norm_num) (by omega)
    norm_num [Discovery.Code240.tally] at zz
    exact zz
  · have zz := H (1/2) (by norm_num) (by omega)
    norm_num [Discovery.Code240.tally] at zz
    exact zz

end Bridge.Readout
