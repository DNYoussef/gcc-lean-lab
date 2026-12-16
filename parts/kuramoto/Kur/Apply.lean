import Kur.Small
open Real Finset
namespace Kur
theorem valid_grid {q : ℕ} {l : ℤ} (hv : valid q l) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 4 ∧ grid q r < 0.683877*q := by
  obtain ⟨h0,h4,hv⟩ := hv
  let r : ℝ := l/1000000
  have low : 0 ≤ r := by unfold r; positivity
  have top : r ≤ 4 := by unfold r; linarith [(show (l:ℝ) ≤ 4000000 by exact_mod_cast h4)]
  refine ⟨r,low,top,?_⟩
  have item_eq (a : ℤ) : max 0 (1+r*b ((a:ℝ)/D)) = (item l a : ℝ)/10^46 := by
    unfold item r b
    rw [Int.cast_max, ← max_div_div_right (by norm_num : (0:ℝ) ≤ 10^46)]
    norm_num [D]
    congr 1
    ring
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
  have s (n : ℕ) : ∑ i ∈ range n, (item l (coeff q i) : ℝ) = total q l n := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [sum_range_succ,ih,total,Int.cast_add]
  unfold grid
  apply lt_of_le_of_lt (sum_le_sum (s:=range q) (fun i hi => each i (mem_range.mp hi)))
  rw [sum_add_distrib,← sum_div,s,sum_const,card_range,nsmul_eq_mul]
  have e : (10:ℝ) * total q l q < 6838764 * (D:ℝ)^2 * q := by exact_mod_cast hv
  norm_num [D] at e
  linarith
