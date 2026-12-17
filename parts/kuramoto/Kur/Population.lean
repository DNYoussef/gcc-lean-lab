import Kur.Base

/-!
Kur.Population: the grid kernel summed over a labelling of the oscillators by grid points.

Setting. The q grid points are the angles `center a = a * (2 pi / q)` for `a : Fin q`. The
labelling `z` assigns a grid point to each of the `n` oscillators. For labels `a`, `b` put
`d = center a - center b`; then `K l a b = F l d` is the maximum of `w * (1 + l*b(cos d))` over
weights `0 <= w <= 1`, attained at `w = 0` or `w = 1` (Kur.Base).

What is proved.
- `row`: the row sums of `K` do not depend on the row: `sum_b K l a b = grid q l` for every `a`.
  The grid is a cyclic group, and shifting `b` by `a` permutes the grid points.
- `grouping`, `err_zero`: summing over oscillators equals summing over grid points weighted by
  `count z a`; for `q > 0` the deviations `err z a = count z a - n/q` from an equal split add up
  to 0.
- `population`: for `q > 0` and `0 <= l <= 4`, `sum_i sum_j K l (z i) (z j) <= n * (n/q) * grid q l +
  imbalance z ^ 2`, where `imbalance z = sum_a |err z a|` is the total deviation from an equal
  split.

Idea of `population`. Write `count z a = n/q + err z a` and expand the double sum over grid points.
The main term is `(n/q) * n * grid q l`, since every column of `K` sums to `grid q l` (`row` and
`sym`). The terms with a single `err` vanish because the `err`s add to 0. The remaining term is
`sum err a * err b * K a b`, which is at most `sum |err a| |err b|` because `|K - 1| <= 1` (the
`err`s add to 0, so the constant 1 contributes nothing, and `0 <= K <= 2`), and
`sum |err a| |err b| = imbalance^2`.

We did not find this estimate stated in the sources consulted; it is elementary counting and is
used by `screen` in Kur.Exclude to handle unequal grid populations. The comparison of that file's
bound with the literature is in its header. The
hypotheses `0 <= l` and `l <= 4` are used only to get `K <= 2`.
-/
open Real Finset
noncomputable section
namespace Kur
variable {q n : ℕ}
/-- The angle of grid point `a`: `a` times the spacing `2 pi / q`. -/
def center (a : Fin q) := a.val * step q
/-- The grid kernel `K l a b = F l (center a - center b)`: the largest `w*(1 + l*b(cos d))` over
weights `w` in `[0,1]`, for two oscillators with labels `a` and `b`, where `d = center a - center b`. -/
def K (l : ℝ) (a b : Fin q) := F l (center a-center b)
/-- `K` is symmetric in its two grid points, because `F` depends on the cosine, which is even. -/
theorem sym (l : ℝ) (a b : Fin q) : K l a b = K l b a := by
  unfold K F
  rw [← neg_sub (center a),cos_neg]
/-- Every row of `K` sums to `grid q l`. Reason: adding `a` to the grid point `b` (modulo `q`)
permutes the grid points, and `center (a + b) - center a` is `center b` up to a multiple of `2 pi`
(if the integer indices satisfy `a.val + b.val < q` the difference is `center b`, otherwise it is
`center b - 2 pi`), and both have the same cosine. -/
theorem row (l : ℝ) (a : Fin q) : ∑ b, K l a b = grid q l := by
  haveI : NeZero q := ⟨by have := a.isLt; omega⟩
  -- q times the spacing is one full turn
  have d : (q:ℝ)*step q = 2*π := by
    unfold step
    have : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    field_simp
  -- reindex the sum by b -> a + b, and write `grid q l` as a sum over `Fin q`
  rw [← Equiv.sum_comp (Equiv.addLeft a) (K l a),grid,Finset.sum_range]
  refine sum_congr rfl fun b _ => ?_
  change K l a (a+b) = F l (center b)
  rw [sym]
  unfold K center
  rw [Fin.val_add]
  -- no wrap-around: (a + b) spacing minus a spacing is b spacing
  by_cases h : a.val+b.val < q
  · rw [Nat.mod_eq_of_lt h,Nat.cast_add,add_mul,add_sub_cancel_left]
  -- wrap-around: the value is a + b - q, so the difference is b spacing minus 2 pi
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),Nat.cast_sub (by omega),Nat.cast_add]
  rw [show ((a.val:ℝ)+b.val-q)*step q-a.val*step q=b.val*step q-2*π by linarith]
  unfold F
  rw [cos_sub_two_pi]

/-- Number of oscillators assigned label `a`, as a real number. -/
def count (z : Fin n → Fin q) (a : Fin q) : ℝ := ∑ i : Fin n, if z i = a then (1:ℝ) else 0
/-- Deviation of the population of grid point `a` from an equal split `n/q`. -/
def err (z : Fin n → Fin q) (a : Fin q) := count z a - n/(q:ℝ)
/-- Total deviation from an equal split: the sum of `|err z a|` over the grid points. -/
def imbalance (z : Fin n → Fin q) := ∑ a, |err z a|
/-- Summing a function of the label over oscillators equals summing over grid points, weighted by
the number of oscillators at each point: `sum_i f (z i) = sum_a count z a * f a`. Proof: write the
count as a sum of indicators and exchange the two sums. -/
theorem grouping (z : Fin n → Fin q) (f : Fin q → ℝ) :
    ∑ i, f (z i) = ∑ a, count z a * f a := by
  simp only [count,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a i => if z i = a then f a else 0)]
  simp
/-- For `q > 0`, the deviations `err z a = count z a - n/q` add to zero: the labels count each
oscillator once, and the `q` equal shares `n/q` add to `n`. -/
theorem err_zero (z : Fin n → Fin q) (hq : 0 < q) : ∑ a, err z a = 0 := by
  -- the counts add up to n: `grouping` with the constant function 1
  have h := grouping z (fun _ => 1)
  simp at h
  have h' : (q:ℝ) ≠ 0 := by positivity
  simp [err,sum_sub_distrib,← h,h']
  field_simp
  ring
/-- Population bound. For `q > 0` and `0 <= l <= 4`, the kernel summed over all pairs of oscillators
is at most the equal-split value plus the square of the imbalance:
`sum_i sum_j K l (z i) (z j) <= n * (n/q) * grid q l + imbalance z ^ 2`. See the header for the
idea. For `q >= 2`, `q /= 4`, `cert` in Kur.Exclude supplies a multiplier `l` in `[0,4]` with
`grid q l < 0.683877 q`; the population bound then controls the sum over pairs of oscillators for
that `l`. -/
theorem population (z : Fin n → Fin q) (hq : 0 < q) {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 4) :
    ∑ i, ∑ j, K l (z i) (z j) ≤ (n:ℝ)*(n/(q:ℝ))*grid q l + imbalance z ^ 2 := by
  -- the errors add up to 0, and the counts add up to n
  have h := err_zero z hq
  have p := grouping z (fun _ => 1)
  simp at p
  let r := (n:ℝ)/q
  -- key: err a * err b * (K - 1) <= |err a| |err b|, because |K - 1| <= 1
  have key (a b : Fin q) : err z a * (err z b * (K l a b - 1)) ≤ |err z a| * |err z b| := by
    have k : |K l a b - 1| ≤ 1 := by
      unfold K F
      rw [abs_le]
      constructor
      -- K >= 0, so K - 1 >= -1
      · linarith [le_max_left (0:ℝ) (1+l*Kur.b (cos (center a-center b)))]
      -- K - 1 <= 1: the square (c - 1/2)^2 >= 0 gives b(c) = c (1 - c) <= 1/4, and since
      -- 0 <= l <= 4 the bracket is 1 + l*b(c) <= 1 + l/4 <= 2
      · rw [sub_le_iff_le_add,max_le_iff]
        unfold Kur.b
        constructor
        · norm_num
        · nlinarith [mul_nonneg hl (sq_nonneg (cos (center a-center b)-1/2))]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) k
  -- one term of the expansion: count a = r + err a, so
  -- count a * count b * K <= r * count b * K + r * err a * K + err a * err b + |err a| |err b|
  have e (a b : Fin q) :
      count z a * (count z b * K l a b) ≤
      r*(count z b*K l a b) + r*(err z a * K l a b) + err z a * err z b +
        |err z a| * |err z b| := by
    have w := key a b
    unfold err at *
    unfold r
    linarith
  -- columns of K also sum to grid q l, by symmetry and `row`
  have col (b : Fin q) : ∑ a, K l a b = grid q l := by
    simp_rw [fun a => sym l a b]
    exact row l b
  -- sum the one-term bound over all pairs of grid points
  have m := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => e a b))
  -- first sum: r * (sum_b count b * (sum_a K a b)) = r * n * grid q l
  have g1 : (∑ a, ∑ b, r*(count z b*K l a b)) = r*((n:ℝ)*grid q l) := by
    rw [sum_comm]
    simp_rw [← mul_sum,col,← sum_mul,← p]
  -- second sum: r * (sum_a err a) * grid q l = 0
  have g2 : (∑ a, ∑ b, r*(err z a*K l a b)) = 0 := by
    simp_rw [← mul_sum,row,← sum_mul,h,zero_mul,mul_zero]
  simp only [sum_add_distrib] at m
  rw [g1,g2] at m
  -- the double sum over oscillators equals the double sum over grid points, by `grouping` twice
  have ag : (∑ i, ∑ j, K l (z i) (z j)) = ∑ a, ∑ b, count z a * (count z b * K l a b) := by
    rw [grouping z (fun a => ∑ j, K l a (z j))]
    simp_rw [fun a => grouping z (K l a),mul_sum]
  rw [ag]
  apply m.trans
  -- the third sum, sum_a sum_b err a * err b, is (sum err)^2 = 0, and the last is imbalance^2
  simp only [← mul_sum,h,mul_zero,sum_const_zero,← sum_mul]
  unfold imbalance r; exact le_of_eq (by ring)
