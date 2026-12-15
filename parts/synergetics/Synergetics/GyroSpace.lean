import Synergetics.Gyrovector
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Positivity

/-!
# Scalar multiplication in the Möbius disk

Every diameter is parametrized by signed rapidity. Scaling multiplies
that parameter by a real number. Negative parameters reverse direction.
The laws hold on the entire open disk, including at the origin.
-/
set_option autoImplicit false
namespace Synergetics.Gyro
open ComplexConjugate
noncomputable section

def rapid (r : ℝ) : ℝ := Real.log ((1+r)/(1-r))/2

theorem tanh_bounds (t : ℝ) : |Real.tanh t| < 1 := by
  have h := Real.cosh_pos t
  rw [Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos h,div_lt_one h,abs_lt]
  constructor
  · linarith [Real.cosh_add_sinh t,Real.exp_pos t]
  · exact Real.sinh_lt_cosh t

theorem tanh_positive {t : ℝ} (h : 0 < t) : 0 < Real.tanh t := by
  have ht : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (by linarith [Real.cosh_add_sinh t,Real.cosh_sub_sinh t]) (Real.cosh_pos _)

private theorem ratio_tanh (t : ℝ) :
    (1+Real.tanh t)/(1-Real.tanh t) = Real.exp (t+t) := by
  have hpos := sub_pos.mpr (abs_lt.mp (tanh_bounds t)).2
  rw [← sub_neg_eq_add t t, Real.exp_sub, div_eq_div_iff hpos.ne' (Real.exp_pos _).ne',
    ← Real.cosh_add_sinh t, ← Real.cosh_sub_sinh t, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']

theorem rapid_tanh (t : ℝ) : rapid (Real.tanh t) = t := by
  rw [rapid,ratio_tanh,Real.log_exp]
  ring

theorem tanh_rapid {r : ℝ} (hr : |r| < 1) : Real.tanh (rapid r) = r := by
  have hr₁ : 0 < 1-r := sub_pos.mpr (abs_lt.mp hr).2
  have hr₂ : 0 < 1+r := by linarith [(abs_lt.mp hr).1]
  have hpos := sub_pos.mpr (abs_lt.mp (tanh_bounds (rapid r))).2
  have he := ratio_tanh (rapid r)
  rw [show rapid r + rapid r = Real.log ((1+r)/(1-r)) by unfold rapid; ring,
    Real.exp_log (div_pos hr₂ hr₁),div_eq_div_iff hpos.ne' hr₁.ne'] at he
  linarith

theorem tanh_sum (s t : ℝ) :
    Real.tanh (s+t) = (Real.tanh s + Real.tanh t)/(1+Real.tanh s*Real.tanh t) := by
  have h : 0 < 1 + Real.tanh s*Real.tanh t := by
    have hn : |Real.tanh s * Real.tanh t| < 1 := by
      rw [abs_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (tanh_bounds s) (tanh_bounds t).le
    linarith [abs_lt.mp hn]
  rw [Real.tanh_eq_sinh_div_cosh (s+t),
    div_eq_div_iff (Real.cosh_pos _).ne' h.ne',
    Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add,Real.cosh_add]
  field_simp [(Real.cosh_pos s).ne',(Real.cosh_pos t).ne']

/-- A direction on the unit circle. -/
abbrev Heading := {u : ℂ // Complex.normSq u = 1}

theorem heading_norm (u : Heading) : ‖u.1‖ = 1 := by
  have h : ‖u.1‖^2 = 1 := (Complex.sq_norm _).trans u.2
  nlinarith [norm_nonneg u.1]

def invertHeading (u : Heading) : Heading := ⟨-u.1, by rw [Complex.normSq_neg,u.2]⟩

/-- Signed rapidity t on the oriented diameter u. -/
def line (u : Heading) (t : ℝ) : Disk :=
  ⟨u.1 * (Real.tanh t : ℂ), by
    rw [Complex.normSq_mul,u.2,one_mul,Complex.normSq_ofReal,← pow_two]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (tanh_bounds t)⟩

theorem line_norm (u : Heading) (t : ℝ) : ‖(line u t).1‖ = |Real.tanh t| := by
  rw [line,norm_mul,heading_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]

theorem line_zero (u : Heading) : line u 0 = origin := by
  apply Subtype.ext
  simp only [line,origin,Real.tanh_zero,Complex.ofReal_zero,mul_zero]

theorem line_neg (u : Heading) (t : ℝ) : line u (-t) = opposite (line u t) := by
  apply Subtype.ext
  simp only [line,opposite,Real.tanh_neg,Complex.ofReal_neg,mul_neg]

theorem line_reverse (u : Heading) (t : ℝ) : line (invertHeading u) t = line u (-t) := by
  rw [line_neg]
  apply Subtype.ext
  simp only [line,invertHeading,opposite,neg_mul]

/-- Rapidity converts gyroaddition on a diameter into ordinary addition. -/
theorem line_add (u : Heading) (s t : ℝ) :
    line u (s+t) = add (line u s) (line u t) := by
  have he : den (line u s) (line u t) = ((1 + Real.tanh s * Real.tanh t : ℝ) : ℂ) := by
    simp only [den,line,map_mul,Complex.conj_ofReal,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_one]
    calc
      _ = 1 + (u.1 * conj u.1) * (↑(Real.tanh s) * ↑(Real.tanh t)) := by ring
      _ = _ := by rw [Complex.mul_conj,u.2,Complex.ofReal_one,one_mul]
  apply Subtype.ext
  rw [add_val,he]
  simp only [line,tanh_sum,Complex.ofReal_div,Complex.ofReal_add]
  rw [← mul_add, mul_div_assoc]

theorem line_injective (u : Heading) : Function.Injective (line u) := by
  intro s t he
  have hn : u.1 ≠ 0 := norm_pos_iff.mp (by rw [heading_norm]; exact zero_lt_one)
  have ha : (Real.tanh s : ℂ) = (Real.tanh t : ℂ) :=
    mul_left_cancel₀ hn (congrArg Subtype.val he)
  exact (rapid_tanh s).symm.trans ((congrArg rapid (Complex.ofReal_injective ha)).trans
    (rapid_tanh t))

/-- The choice at zero is immaterial since its rapidity is zero. -/
def heading (x : Disk) : Heading :=
  if h : x.1 = 0 then ⟨1,by simp⟩ else
    ⟨x.1 / (‖x.1‖ : ℂ), by
      rw [Complex.normSq_div,Complex.normSq_ofReal,← pow_two,Complex.sq_norm]
      exact div_self (mt Complex.normSq_eq_zero.mp h)⟩

theorem heading_mul (x : Disk) : (heading x).1 * (‖x.1‖ : ℂ) = x.1 := by
  unfold heading
  split
  · rename_i h
    simp [h]
  · rename_i h
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

def length (x : Disk) : ℝ := rapid ‖x.1‖

theorem line_length (x : Disk) : line (heading x) (length x) = x := by
  apply Subtype.ext
  have h : |‖x.1‖| < 1 := by rw [abs_of_nonneg (norm_nonneg _)]; exact disk_norm x
  simp only [line,length,tanh_rapid h,heading_mul]

/-- Multiplication by a real scalar via the signed radius on a diameter. -/
def scale (r : ℝ) (x : Disk) : Disk := line (heading x) (r * length x)

theorem scale_origin (r : ℝ) : scale r origin = origin := by
  have h : length origin = 0 := by simp [length,origin,rapid]
  rw [scale,h,mul_zero,line_zero]

private theorem scale_line_pos (r : ℝ) (u : Heading) {t : ℝ} (ht : 0 < t) :
    scale r (line u t) = line u (r*t) := by
  have hn : ‖(line u t).1‖ = Real.tanh t := by
    rw [line_norm,abs_of_pos (tanh_positive ht)]
  have hd : heading (line u t) = u := by
    apply Subtype.ext
    have eq := heading_mul (line u t)
    rw [hn] at eq
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (tanh_positive ht).ne') eq
  rw [scale,hd,length,hn,rapid_tanh]

theorem scale_line (r : ℝ) (u : Heading) (t : ℝ) :
    scale r (line u t) = line u (r*t) := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · have e := scale_line_pos r (invertHeading u) (neg_pos.mpr h)
    rw [line_reverse,neg_neg,line_reverse,mul_neg,neg_neg] at e
    exact e
  · rw [mul_zero,line_zero,scale_origin]
  · exact scale_line_pos _ _ h

theorem scale_one (x : Disk) : scale 1 x = x := by
  rw [scale,one_mul,line_length]

theorem scale_zero (x : Disk) : scale 0 x = origin := by
  rw [scale,zero_mul,line_zero]

theorem scale_neg_one (x : Disk) : scale (-1) x = opposite x := by
  rw [scale,neg_one_mul,line_neg,line_length]

theorem scale_add (r s : ℝ) (x : Disk) :
    scale (r+s) x = add (scale r x) (scale s x) := by
  rw [scale,add_mul,line_add,scale,scale]

theorem scale_mul (r s : ℝ) (x : Disk) : scale (r*s) x = scale r (scale s x) := by
  change line (heading x) ((r*s)*length x) = scale r (line (heading x) (s*length x))
  rw [scale_line,mul_assoc]

theorem scale_distributes_on_line (r s t : ℝ) (u : Heading) :
    scale r (add (line u s) (line u t)) = add (scale r (line u s)) (scale r (line u t)) := by
  rw [← line_add,scale_line,mul_add,line_add,scale_line,scale_line]

def turn (a b : Disk) (u : Heading) : Heading :=
  ⟨phase a b * u.1, by rw [Complex.normSq_mul,phase_unit,u.2,one_mul]⟩

theorem gyr_line (a b : Disk) (u : Heading) (t : ℝ) :
    gyr a b (line u t) = line (turn a b u) t := by
  apply Subtype.ext
  rw [gyr_val]
  exact (mul_assoc _ _ _).symm

theorem gyr_scale (a b : Disk) (r : ℝ) (x : Disk) :
    gyr a b (scale r x) = scale r (gyr a b x) := by
  rw [← line_length x,scale_line,gyr_line,gyr_line,scale_line]

theorem gyr_collinear (r s : ℝ) (x y : Disk) : gyr (scale r x) (scale s x) y = y := by
  apply (gyr_fixed_iff _ _ _).mpr
  left
  simp only [area,scale,line,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem length_nonneg (x : Disk) : 0 ≤ length x := by
  have h : 0 < 1-‖x.1‖ := sub_pos.mpr (disk_norm x)
  exact div_nonneg (Real.log_nonneg ((one_le_div h).mpr (by linarith [norm_nonneg x.1])))
    (by norm_num)

theorem length_eq_zero (x : Disk) : length x = 0 ↔ x = origin := by
  constructor
  · intro h
    have he := line_length x
    rw [h,line_zero] at he
    exact he.symm
  · rintro rfl
    simp [length,origin,rapid]

theorem line_len (u : Heading) (t : ℝ) : length (line u t) = |t| := by
  rw [length,line_norm]
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [← abs_neg (Real.tanh _), ← Real.tanh_neg,
      abs_of_pos (tanh_positive (neg_pos.mpr ht)),rapid_tanh,abs_of_neg ht]
  · simp [rapid]
  · rw [abs_of_pos (tanh_positive ht),rapid_tanh,abs_of_pos ht]

theorem length_scale (r : ℝ) (x : Disk) : length (scale r x) = |r| * length x := by
  rw [scale,line_len,abs_mul,abs_of_nonneg (length_nonneg x)]

/-- A bound on the radius under gyroaddition. -/
theorem radius_add_le (x y : Disk) :
    ‖(add x y).1‖ ≤ (‖x.1‖ + ‖y.1‖) / (1 + ‖x.1‖ * ‖y.1‖) := by
  have hden : ‖den x y‖ ≤ 1 + ‖x.1‖ * ‖y.1‖ := by
    simpa only [den,norm_one,norm_mul,Complex.norm_conj] using
      (norm_add_le (1:ℂ) (conj x.1 * y.1))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hden 2
  let G := (1-Complex.normSq x.1) * (1-Complex.normSq y.1)
  have hp : 0 < G := mul_pos (sub_pos.mpr x.2) (sub_pos.mpr y.2)
  have he : ‖x.1+y.1‖^2 = ‖den x y‖^2 - G := by
    rw [Complex.sq_norm,Complex.sq_norm]
    exact (eq_sub_iff_add_eq).mpr (by unfold G; linarith [norm_gap x y])
  have hf : (‖x.1‖+‖y.1‖)^2 = (1+‖x.1‖*‖y.1‖)^2 - G := by
    unfold G
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    ring
  rw [add_val,norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (den_ne _ _)) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,he,hf]
  linarith only [mul_le_mul_of_nonneg_left hs hp.le]

theorem tanh_length (x : Disk) : Real.tanh (length x) = ‖x.1‖ := by
  apply tanh_rapid
  rw [abs_of_nonneg (norm_nonneg _)]
  exact disk_norm x

theorem length_add_le (x y : Disk) : length (add x y) ≤ length x + length y := by
  have he := radius_add_le x y
  have hf : ‖(add x y).1‖ ≤ Real.tanh (length x + length y) := by
    rw [tanh_sum,tanh_length,tanh_length]
    exact he
  have hx := sub_pos.mpr (disk_norm (add x y))
  have hy := sub_pos.mpr (abs_lt.mp (tanh_bounds (length x + length y))).2
  calc
    _ ≤ rapid (Real.tanh (length x + length y)) := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Real.log_le_log (div_pos (by positivity) hx)
      rw [div_le_div_iff₀ hx hy]
      linarith
    _ = _ := rapid_tanh _

/-- Poincaré distance for curvature minus one. This is distinct from
the ambient Euclidean distance inherited by the subtype. -/
def distance (x y : Disk) : ℝ := 2 * length (add (opposite x) y)

theorem distance_nonneg (x y : Disk) : 0 ≤ distance x y :=
  mul_nonneg (by norm_num) (length_nonneg _)

theorem distance_eq_zero (x y : Disk) : distance x y = 0 ↔ x = y := by
  rw [distance,mul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),length_eq_zero]
  constructor
  · intro h
    exact add_injective (opposite x) ((opposite_add x).trans h.symm)
  · rintro rfl
    exact opposite_add x

theorem distance_symm (x y : Disk) : distance x y = distance y x := by
  have h : opposite (add y (opposite x)) = add (opposite y) x := by
    apply Subtype.ext
    simp only [opposite,add,den,map_neg,neg_mul,mul_neg,neg_div]
    ring
  rw [distance,distance,gyrocommutative (opposite x) y,← h,length,length,gyr_norm]
  simp only [opposite,norm_neg]

theorem distance_translate (a x y : Disk) :
    distance (add a x) (add a y) = distance x y := by
  rw [distance,distance,translate_difference,length,length,gyr_norm]

theorem distance_triangle (x y z : Disk) :
    distance x z ≤ distance x y + distance y z := by
  have he : add (opposite x) z =
      add (add (opposite x) y) (gyr (opposite x) y (add (opposite y) z)) := by
    rw [← gyroassociative,add_left_cancel]
  have h : length (gyr (opposite x) y (add (opposite y) z)) =
      length (add (opposite y) z) := by
    rw [length,length,gyr_norm]
  rw [distance,distance,distance,he,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (length_add_le _ _).trans (le_of_eq (congrArg (fun a => _ + a) h))

theorem opposite_scale (s : ℝ) (x : Disk) :
    opposite (scale s x) = scale (-s) x := by
  rw [scale,scale,neg_mul,line_neg]

theorem distance_scale (s t : ℝ) (x : Disk) :
    distance (scale s x) (scale t x) = 2 * |t-s| * length x := by
  rw [distance,opposite_scale,← scale_add,neg_add_eq_sub,length_scale,mul_assoc]

/-- Affinely parametrized geodesic through the given ordered endpoints. -/
def geodesic (x y : Disk) (t : ℝ) : Disk :=
  add x (scale t (add (opposite x) y))

theorem geodesic_start (x y : Disk) : geodesic x y 0 = x := by
  rw [geodesic,scale_zero,add_origin]

theorem geodesic_end (x y : Disk) : geodesic x y 1 = y := by
  rw [geodesic,scale_one,add_left_cancel]

theorem geodesic_dist (x y : Disk) (s t : ℝ) :
    distance (geodesic x y s) (geodesic x y t) = |t-s| * distance x y := by
  rw [geodesic,geodesic,distance_translate,distance_scale,distance]
  ring

end

end Synergetics.Gyro
