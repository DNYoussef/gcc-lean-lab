import Kur.Exclude
open Real Finset
namespace Kur
open GK.LogMetric
theorem logMove {x : ℝ} (hx : 0 < x) :
    displacement (freq*log x) ≤ |√x-1| / √(√x) := by
  have f := cos_envelope hx
  have d : displacement (freq*log x)^2 = 2*(1-cos (freq*log x)) := by
    rw [displacement,mul_pow,sq_abs,sin_sq_eq_half_sub,
      show 2*(freq*log x/2) = freq*log x by ring];ring
  rw [le_div_iff₀ (by positivity : 0 < √(√x))]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [mul_pow,d,sq_abs,sq_sqrt (sqrt_nonneg _)]
  linarith [sq_sqrt hx.le]

theorem logExclusion {n q : ℕ} {A : Mat n} {θ : Vec n} {μ : ℝ} (hn : 0 < n) (ha : UnitBox A)
    (hd : Dense A μ) (h : IsLocalMin (energy A) θ) (z : Fin n → Fin q)
    (o : ℝ) (hq : 2 ≤ q) (ne : q ≠ 4) (x : Vec n) (hx : ∀ i, 0 < x i)
    (e : ∀ i, θ i-o-center (z i) = freq*log (x i)) :
    μ < 0.683877 + (imbalance z/n)^2 + 24*((∑ i, |√(x i)-1| / √(√(x i)))/n) := by
  apply (exclusion hn ha hd h z o hq ne).trans_le
  unfold cost
  gcongr with i
  rw [e]; exact logMove (hx i)
end Kur
