import Kur.Small

/-!
Kur.Apply: converting an integer certificate into a real bound on the grid sum.

`valid_grid` says: if the integer arithmetic of `valid q l` (Kur.Small) succeeds, then for the
real multiplier `r = l/10^6` in `[0, 4]` we have `grid q r < 0.683877*q`. Idea: `coeff q i / D`
is within 1/20000000 of `cos(i*step q)` (`approx`), `F` is a `max 0` of a polynomial in the
cosine, so replacing the cosine by its integer approximation changes each term of the grid sum
by at most `r*3/20000000 <= 6e-7`; the certificate gives `total q l q / 10^46 < 0.6838764*q`,
and 0.6838764 + 0.0000006 = 0.683877. Plain bookkeeping with the Lipschitz bounds of Kur.Base; we did
not look for a published source. Used by Kur.Exclude (`cert`).
-/
open Real Finset
namespace Kur

/-- If the integer certificate `valid q l` holds, there is a real `r` in `[0,4]` (namely
`l/10^6`) with `grid q r < 0.683877*q`. Each term of the grid sum is compared with its integer
counterpart `item l (coeff q i)/10^46`, with an error of at most `6e-7` per term. -/
theorem valid_grid {q : ℕ} {l : ℤ} (hv : valid q l) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 4 ∧ grid q r < 0.683877*q := by
  obtain ⟨h0,h4,hv⟩ := hv
  -- rescale the integer multiplier l (in millionths) to the real multiplier r
  let r : ℝ := l/1000000
  have low : 0 ≤ r := by unfold r; positivity
  have top : r ≤ 4 := by unfold r; linarith [(show (l:ℝ) ≤ 4000000 by exact_mod_cast h4)]
  refine ⟨r,low,top,?_⟩
  -- the integer `item` is exactly 10^46 times `max 0 (1 + r*b(a/D))`: clear denominators
  have item_eq (a : ℤ) : max 0 (1+r*b ((a:ℝ)/D)) = (item l a : ℝ)/10^46 := by
    unfold item r b
    rw [Int.cast_max, ← max_div_div_right (by norm_num : (0:ℝ) ≤ 10^46)]
    norm_num [D]
    congr 1
    ring
  -- per-term bound: replacing cos(i*step) by coeff/D moves b by at most 3 times the
  -- approximation error 1/20000000 (`bLip`), `max 0` does not increase it (`maxLip`), and
  -- multiplying by r <= 4 gives at most 4*3/20000000 = 6e-7
  have each (i : ℕ) (hi : i < q) :
      F r (i*step q) ≤ (item l (coeff q i) : ℝ)/10^46 + 0.0000006 := by
    rw [← item_eq]
    have t := approx hi
    have h := bLip t.2 (abs_cos_le_one (i*step q))
    have m := maxLip (1+r*b ((coeff q i:ℝ)/D)) (1+r*b (cos (i*step q)))
    rw [show 1+r*b ((coeff q i:ℝ)/D)-(1+r*b (cos (i*step q))) =
      r*(b ((coeff q i:ℝ)/D)-b (cos (i*step q))) by ring,abs_mul,abs_of_nonneg low] at m
    unfold F
    linarith [(abs_le.mp m).1, t.1, mul_le_mul_of_nonneg_right top
      (abs_nonneg (b ((coeff q i:ℝ)/D)-b (cos (i*step q))))]
  -- the running integer total `total q l n` is the sum of the first n integer items
  have s (n : ℕ) : ∑ i ∈ range n, (item l (coeff q i) : ℝ) = total q l n := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [sum_range_succ,ih,total,Int.cast_add]
  unfold grid
  -- add up the per-term bounds over i < q, then split the sum of (item/10^46 + 6e-7)
  apply lt_of_le_of_lt (sum_le_sum (s:=range q) (fun i hi => each i (mem_range.mp hi)))
  rw [sum_add_distrib,← sum_div,s,sum_const,card_range,nsmul_eq_mul]
  -- the certificate `10*total < 6838764*D^2*q`, divided by 10^47, is total/10^46 < 0.6838764*q
  have e : (10:ℝ) * total q l q < 6838764 * (D:ℝ)^2 * q := by exact_mod_cast hv
  norm_num [D] at e
  linarith
