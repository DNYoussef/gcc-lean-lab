import GKRelatives.Maslov
import CrossMath.Maslov

/-! The positive temperature probe is a sum of the actual Maslov operators
from the two libraries. The same row family must be used in all four readings. -/

/-!
What this file supplies. A "probe" of a family of finite sets (called rows) of positions, at
two positions `i` and `j`. Every position starts with strength 1. For nonnegative boosts `a`
and `b`, position `i` gets an extra strength `a` and position `j` an extra strength `b`.
Each row is read by the soft maximum at temperature 1 of the logs of the strengths; when all
strengths are positive this is `log (sum of the strengths in the row)`. The readings are
added over the rows to give a total `R(a,b)`. The probe `interaction` is the second
difference `R(a,0) + R(0,b) - R(a,b) - R(0,0)`.

What it proves, in plain words. A row that contains neither `i` nor `j`, or only one of
them, contributes 0 to the second difference, because the single-position terms cancel. For
nonnegative boosts, a row of size `d` that contains both contributes `gap d a b`
(`weighted_interaction`). So for rows of equal size `d` the interaction is the number of
rows holding both positions times `gap d a b` (`interaction_eq`). Choosing, for `d > 0` and
`q > 1`, the strengths `d*q` and `d*(q^2-1)` makes the gap exactly `log q` (`program`), so
the interaction becomes (number of rows holding both `i` and `j`) times `log q`
(`programmed`). This turns an incidence count into a real number that can be read off. Files
that use it: `Bridge.Geometry`, `Bridge.Readout`, `Recon.Counts`.

Idea of the argument. The soft maximum at positive temperature is an exact formula, so no
limit is taken: with strengths 1 plus boosts, the reading of a nonempty row is the log of
its size plus the boosts of the marked positions that lie in it (`readRow_eq`); an empty row
reads 0 under Lean's convention `Real.log 0 = 0`. The second difference then cancels
everything except the term where both marks sit in the same row. The remaining algebra is
the identity `(d+dq)(d+d(q^2-1)) / ((d+dq+d(q^2-1)) d) = q`.

Route compared with the literature. [Litvinov2005] gives the binary Maslov addition at
positive temperature `h`, which tends to the maximum as `h` goes to 0. Iterating it gives
the finite log-sum-exp formula, and the probe uses it at `h = 1`. [Blanchard2019] gives the
temperature-1 bounds `M <= log sum exp <= M + log n` for log-sum-exp (section 4, equations
(22) and (23)); applying them to the inputs divided by `h` and multiplying by `h > 0` bounds
the soft maximum between `M` and `M + h * log n`. The imported theorem
`GK.Maslov.finite_bounds` proves this scaled statement. `same_soft_max` equates the two
library definitions, and `generated` takes the logarithm of the power-scale sum. We did not
find the use of a second difference of log-sum-exp readings to count rows containing two
given positions stated in the sources consulted, and we read no published proof of that step
to compare with.

References.
[Litvinov2005] G. L. Litvinov, "The Maslov Dequantization, Idempotent and Tropical
Mathematics: a Very Brief Introduction", arXiv:math/0501038, 2005 (section 2, full text
read).
[Blanchard2019] P. Blanchard, D. J. Higham and N. J. Higham, "Accurate Computation of the
Log-Sum-Exp and Softmax Functions", arXiv:1909.03469, 2019 (section 4).
-/
noncomputable section
namespace Bridge.Probes
open Finset Real

variable {I J : Type*}

/-- The two library expressions, the `GK` soft maximum and the `CrossMath` finite soft maximum, are
definitionally equal for every real `h`. For `h > 0` and a nonempty row they give the usual finite
soft maximum. -/
theorem same_soft_max (s : Finset I) (p : I → ℝ) (h : ℝ) :
    GK.Maslov.smoothMax h s p = CrossMath.Maslov.finiteSoft s p h := rfl

/-- For `h > 0`, the power-scale sum of `exp x` and `exp y` is obtained by taking their `1/h` powers,
adding, then raising the result to `h`. Its logarithm is `h * log (exp (x/h) + exp (y/h))`, the
Maslov sum `GK.Maslov.plus h x y`. The proof is `CrossMath.Maslov.power_add_log`. -/
theorem generated (x y : ℝ) {h : ℝ} (hh : 0 < h) :
    log (GK.add (GK.power h hh.ne') (exp x) (exp y)) = GK.Maslov.plus h x y :=
  CrossMath.Maslov.power_add_log hh x y

variable [DecidableEq I]

/-- The log of the strength at position `k`: baseline 1, plus `a` if `k = i`, plus `b` if `k = j`. On a
nonempty row with positive strengths, exponentiating the log strengths recovers the strengths, so
the temperature-1 soft maximum is the logarithm of their sum. For the empty row, Lean gives the
reading 0. -/
def stimulus (i j : I) (a b : ℝ) (k : I) : ℝ :=
  log (1 + (if k = i then a else 0) + (if k = j then b else 0))

/-- The reading of one row `s`: the soft maximum at temperature 1 of the stimulus over `s`. -/
def readRow (s : Finset I) (i j : I) (a b : ℝ) : ℝ :=
  GK.Maslov.smoothMax 1 s (stimulus i j a b)

/-- For `a, b >= 0`, the reading of a row `s` is
`log (card s + a * [i in s] + b * [j in s])`. Each position contributes its strength
`1 + a [k = i] + b [k = j]`, which is positive, so `exp (log _)` cancels. Summing the 1's
gives the size of the row, and the two indicator sums pick out `i` and `j` when they lie
in `s`. -/
theorem readRow_eq (s : Finset I) (i j : I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    readRow s i j a b =
    log (s.card + (if i ∈ s then a else 0) + (if j ∈ s then b else 0)) := by
  -- unfold the soft maximum at temperature 1: the log of a sum of `exp (log strength)`
  simp only [readRow, GK.Maslov.smoothMax, div_one, one_mul, stimulus]
  -- each strength is 1 plus nonnegative terms, hence positive, so `exp (log x) = x` can be used
  have pos (k : I) : 0 < 1 + (if k = i then a else 0) + (if k = j then b else 0) := by
    split_ifs <;> linarith
  -- cancel exp and log, split the sum into the constants (giving the row size) and the
  -- two indicator sums, which pick out `i` and `j` when they are in the row
  simp only [exp_log (pos _),sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq']

/-- For nonnegative boosts, a row of size `d` containing both marked positions contributes `log (d+a) +
log (d+b) - log (d+a+b) - log d` to the second difference. -/
def gap (d a b : ℝ) : ℝ :=
  log (d+a) + log (d+b) - log (d+a+b) - log d

/-- For `d > 0` and `a, b >= 0` all factors are positive, so the log of the quotient is the difference
of the logs and the log of each product is the sum of its factors' logs; this writes the gap as the
log of `(d+a)(d+b) / ((d+a+b) d)`. -/
theorem gap_eq {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gap d a b = log ((d+a)*(d+b)/((d+a+b)*d)) := by
  -- split the log of the quotient and of the products into sums of logs (all factors positive)
  rw [gap, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  -- both sides are now the same combination of the four logs; `ring` checks the rearrangement
  ring

/-- For `d, a, b > 0` the gap is positive: the ratio in `gap_eq` exceeds 1 because
`(d+a)(d+b) - (d+a+b) d = a b > 0`. -/
theorem gap_pos {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    0 < gap d a b := by
  rw [gap_eq hd ha.le hb.le]
  -- the log is positive when the ratio is greater than 1
  apply log_pos
  -- clear the positive denominator: need `(d+a+b) d < (d+a)(d+b)`
  rw [lt_div_iff₀ (by positivity)]
  -- the difference of the two sides is `a b`, which is positive by `mul_pos`
  nlinarith [mul_pos ha hb]

/-- For positive `d` and real `q > 1`, strengths `d*q` and `d*(q^2-1)` give gap `log q`.
Indeed `d+dq = d(1+q)`, `d+d(q^2-1) = d q^2` and `d+dq+d(q^2-1) = d q (1+q)`, so the ratio of
`gap_eq` is `d(1+q) d q^2 / (d q (1+q) d) = q`. -/
theorem program {d q : ℝ} (hd : 0 < d) (hq : 1 < q) :
    gap d (d*q) (d*(q^2-1)) = log q := by
  -- `q > 1` makes `q^2 - 1` positive, so both strengths are nonnegative
  have h : 0 < q^2-1 := by nlinarith
  rw [gap_eq hd (by positivity) (by positivity)]
  -- it remains to show the ratio equals `q`
  congr 1
  -- clear the denominator; what is left is a polynomial identity in `d` and `q`
  rw [div_eq_iff (by positivity)]
  ring

variable [Fintype J]

/-- The total reading of a family `S` of rows: the sum over rows of the row readings. -/
def read (S : J → Finset I) (i j : I) (a b : ℝ) : ℝ :=
  ∑ r, readRow (S r) i j a b

/-- The second difference of the total reading: add the two single-mark readings, then subtract the
reading with both marks and the reading with neither. For nonnegative boosts this leaves the
contribution of the rows containing both marked positions (`weighted_interaction`). -/
def interaction (S : J → Finset I) (i j : I) (a b : ℝ) : ℝ :=
  read S i j a 0 + read S i j 0 b - read S i j a b - read S i j 0 0

/-- The number of rows of `S` that contain both `i` and `j`. -/
def shared (S : J → Finset I) (i j : I) : ℕ :=
  (univ.filter fun r => i ∈ S r ∧ j ∈ S r).card

/-- For `a, b >= 0` the interaction equals the sum, over the rows that contain both `i` and `j`, of `gap
(card of the row) a b`. Row by row, the second difference of `log (card + a [i in row] + b [j in
row])` is 0 unless both marks lie in the row: if `j` is absent, the second boost changes neither
reading, so the two pairs of equal readings cancel, and likewise if `i` is absent. -/
theorem weighted_interaction (S : J → Finset I) (i j : I) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    interaction S i j a b =
      ∑ r, if i ∈ S r ∧ j ∈ S r then gap (S r).card a b else 0 := by
  -- expand the interaction and combine the four sums over rows into one sum of per-row differences
  simp only [interaction, read, ← sum_add_distrib, ← sum_sub_distrib]
  -- compare the two sums row by row
  apply sum_congr rfl
  intro r _
  rw [readRow_eq _ _ _ ha le_rfl, readRow_eq _ _ _ le_rfl hb, readRow_eq _ _ _ ha hb,
    readRow_eq _ _ _ le_rfl le_rfl]
  -- when both marks are present the first branch gives `gap` by definition; in each other branch one
  -- boost has no effect on the row, so the four readings cancel in equal pairs
  by_cases u : i ∈ S r <;> by_cases v : j ∈ S r <;> simp [u,v,gap]

/-- If every row has size `d`, the interaction is `shared S i j * gap d a b` (for `a, b >= 0`): in
`weighted_interaction` the sum is filtered to the rows containing both marks, and each retained term
is the same number `gap d a b`, so the sum is that number times the count of such rows. -/
theorem interaction_eq (S : J → Finset I) {d : ℕ} (reg : ∀ r, (S r).card = d)
    (i j : I) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    interaction S i j a b = (shared S i j : ℝ) * gap d a b := by
  rw [weighted_interaction S i j ha hb]
  simp only [reg,← sum_filter,sum_const,nsmul_eq_mul,shared]

/-- The programmed probe: for rows of equal positive size `d` and `q > 1`, with strengths
`d*q` and `d*(q^2-1)` the interaction is `shared S i j * log q`. It combines `interaction_eq`
with `program`; this is the tool that reads an incidence count as a multiple of `log q`. -/
theorem programmed (S : J → Finset I) {d : ℕ} (hd : 0 < d) (reg : ∀ r, (S r).card = d)
    (i j : I) {q : ℝ} (hq : 1 < q) :
    interaction S i j (d*q) (d*(q^2-1)) = (shared S i j : ℝ)*log q := by
  -- `q > 1` makes `q^2 - 1` positive, so both strengths are nonnegative
  have h : 0 < q^2-1 := by nlinarith
  rw [interaction_eq S reg i j (by positivity) (by positivity),program (by positivity) hq]

end Bridge.Probes
