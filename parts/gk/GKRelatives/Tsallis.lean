import GrossmanKatz

/-!
# Tsallis–Borges arithmetic and its generator

The open component containing zero is a GK realm for the q-sum. The
Borges q-product on positive numbers is a *partial* operation, with its own
domain. We do not identify it with field multiplication transported along
the same chart. No continuation by clipping is assumed.
-/

noncomputable section
open Filter Topology Set
namespace GK.Tsallis

abbrev Realm (q : ℝ) := {x : ℝ // 0 < 1 + (1-q)*x}

def encode (q t : ℝ) := if q = 1 then t else (Real.exp ((1-q)*t) - 1)/(1-q)
def decode (q x : ℝ) := if q = 1 then x else Real.log (1+(1-q)*x)/(1-q)

@[simp] theorem base_encode (q t : ℝ) :
    1 + (1-q)*encode q t = Real.exp ((1-q)*t) := by
  by_cases h : q = 1
  · simp [h]
  rw [encode, if_neg h, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]
  ring

@[simp] theorem decode_encode (q t : ℝ) : decode q (encode q t) = t := by
  by_cases h : q = 1
  · simp [h, decode, encode]
  rw [decode, if_neg h, base_encode, Real.log_exp, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm h))]

theorem encode_decode (q x : ℝ) (hx : 0 < 1+(1-q)*x) : encode q (decode q x) = x := by
  by_cases h : q = 1
  · simp [h, decode, encode]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm h))
  apply add_left_cancel (a := (1:ℝ))
  rw [base_encode, decode, if_neg h, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h)), Real.exp_log hx]

def chart (q : ℝ) : Scale (Realm q) where
  toFun t := ⟨encode q t, by rw [base_encode]; exact Real.exp_pos _⟩
  invFun x := decode q x.val
  left_inv := decode_encode q
  right_inv x := Subtype.ext (encode_decode q x.val x.property)

def qsum (q x y : ℝ) := x + y + (1-q)*x*y

theorem base_qsum (q x y : ℝ) :
    1 + (1-q)*qsum q x y = (1+(1-q)*x)*(1+(1-q)*y) := by unfold qsum; ring

theorem qsum_comm (q x y : ℝ) : qsum q x y = qsum q y x := by unfold qsum; ring

theorem qsum_assoc (q x y z : ℝ) :
    qsum q (qsum q x y) z = qsum q x (qsum q y z) := by unfold qsum; ring

@[simp] theorem qsum_one (x y : ℝ) : qsum 1 x y = x + y := by simp [qsum]
@[simp] theorem qsum_zero (q x : ℝ) : qsum q x 0 = x := by simp [qsum]

variable {q : ℝ}

theorem qsum_inverse (x : Realm q) : qsum q x.val (-x.val / (1+(1-q)*x.val)) = 0 := by
  have h := x.property.ne'
  unfold qsum
  have e : x.val + -x.val / (1+(1-q)*x.val) + (1-q)*x.val*(-x.val / (1+(1-q)*x.val)) =
      x.val - x.val * ((1+(1-q)*x.val) / (1+(1-q)*x.val)) := by ring
  rw [e, div_self h, mul_one, sub_self]

theorem generated_add (x y : Realm q) :
    (GK.add (chart q) x y).val = qsum q x.val y.val := by
  let z : Realm q := ⟨qsum q x.val y.val, by rw [base_qsum]; exact mul_pos x.property y.property⟩
  suffices GK.add (chart q) x y = z from congrArg Subtype.val this
  apply (chart q).symm.injective
  rw [GK.add, Equiv.symm_apply_apply]
  change decode q x.val + decode q y.val = decode q (qsum q x.val y.val)
  by_cases h : q = 1
  · simp [decode, h]
  simp only [decode, if_neg h, base_qsum, Real.log_mul x.property.ne' y.property.ne', add_div]

/-- q-log and q-exponential are inverse changes of scale. -/
def qlog (q : ℝ) (x : Pos) := GK.convert geometric (chart q) x
def qexp (q : ℝ) (x : Realm q) := GK.convert (chart q) geometric x

@[simp] theorem log_exp (x : Realm q) : qlog q (qexp q x) = x := by simp [qlog, qexp, GK.convert]
@[simp] theorem exp_log (q : ℝ) (x : Pos) : qexp q (qlog q x) = x := by simp only [qlog, qexp, GK.convert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem val_log (hq : q ≠ 1) (x : Pos) :
    (qlog q x).val = (x.val ^ (1-q) - 1)/(1-q) := by
  change encode q (Real.log x.val) = _
  rw [encode, if_neg hq, Real.rpow_def_of_pos x.property, mul_comm (1-q)]

theorem val_exp (hq : q ≠ 1) (x : Realm q) :
    (qexp q x).val = (1 + (1-q)*x.val) ^ (1/(1-q)) := by
  change Real.exp (decode q x.val) = _
  rw [decode, if_neg hq, Real.rpow_def_of_pos x.property, one_div, div_eq_mul_inv]

@[simp] theorem val_log_one (x : Pos) : (qlog 1 x).val = Real.log x.val := if_pos rfl
@[simp] theorem val_exp_one (x : Realm 1) : (qexp 1 x).val = Real.exp x.val :=
  congrArg Real.exp (show decode 1 x.val = x.val from if_pos rfl)

theorem log_mul (q : ℝ) (x y : Pos) :
    (qlog q ⟨x.val*y.val,mul_pos x.property y.property⟩).val =
      qsum q (qlog q x).val (qlog q y).val := by
  rw [← generated_add]
  simp only [qlog, GK.convert, geometric_symm, Real.log_mul x.property.ne' y.property.ne',
    GK.add, Equiv.symm_apply_apply]

/-- Domain of the positive, unclipped Borges product. -/
def Admissible (q : ℝ) (x y : Pos) := 0 < 1+(1-q)*((qlog q x).val + (qlog q y).val)

def qprod (q : ℝ) (x y : Pos) (h : Admissible q x y) : Pos :=
  qexp q ⟨(qlog q x).val + (qlog q y).val, h⟩

variable {x y z : Pos}

theorem product_base (hq : q ≠ 1) (x y : Pos) :
    1+(1-q)*((qlog q x).val + (qlog q y).val) = x.val^(1-q) + y.val^(1-q) - 1 := by
  rw [val_log hq, val_log hq, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hq.symm),
    mul_div_cancel₀ _ (sub_ne_zero.mpr hq.symm)]
  ring

theorem admissible_iff (hq : q ≠ 1) :
    Admissible q x y ↔ 0 < x.val^(1-q) + y.val^(1-q) - 1 := by
  rw [Admissible, product_base hq]

theorem val_prod (hq : q ≠ 1) (h : Admissible q x y) :
    (qprod q x y h).val = (x.val^(1-q) + y.val^(1-q) - 1) ^ (1/(1-q)) := by
  rw [qprod, val_exp hq, product_base hq]

theorem prod_one (h : Admissible 1 x y) : (qprod 1 x y h).val = x.val * y.val := by
  rw [qprod, val_exp_one]
  simp only [val_log_one, Real.exp_add, Real.exp_log x.property, Real.exp_log y.property]

@[simp] theorem log_prod (h : Admissible q x y) :
    (qlog q (qprod q x y h)).val = (qlog q x).val + (qlog q y).val := by rw [qprod, log_exp]

theorem prod_assoc (hxy : Admissible q x y) (hyz : Admissible q y z)
    (hl : Admissible q (qprod q x y hxy) z) (hr : Admissible q x (qprod q y z hyz)) :
    qprod q (qprod q x y hxy) z hl = qprod q x (qprod q y z hyz) hr := by
  apply Function.LeftInverse.injective (exp_log q)
  exact Subtype.ext (by simp [add_assoc])

theorem cutoff : ¬ Admissible 0 ⟨1/4,by norm_num⟩ ⟨1/4,by norm_num⟩ := by
  rw [admissible_iff (by norm_num : (0:ℝ) ≠ 1)]
  norm_num

theorem encode_limit (t : ℝ) : Tendsto (fun q => encode q t) (𝓝[≠] 1) (𝓝 t) := by
  have hd : HasDerivAt (fun r : ℝ => Real.exp (r*t)) t 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const t).exp
  have hs : Tendsto (fun q : ℝ => 1-q) (𝓝[≠] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_const.sub continuous_id : Continuous (fun q : ℝ => 1-q)).continuousWithinAt (s := {1}ᶜ) (x := 1)).tendsto
    · filter_upwards [eventually_mem_nhdsWithin] with q hq
      exact sub_ne_zero.mpr (Ne.symm (show q ≠ 1 from hq))
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).comp hs).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with q hq
  simp [slope_def_field, encode, show q ≠ 1 from hq]

theorem log_limit (x : Pos) :
    Tendsto (fun q => (qlog q x).val) (𝓝[≠] 1) (𝓝 (Real.log x.val)) :=
  encode_limit (Real.log x.val)

/-- Differential form in generated input coordinates. -/
theorem hasDerivAt_encode (q t : ℝ) :
    HasDerivAt (encode q) (1+(1-q)*encode q t) t := by
  rw [base_encode]
  unfold encode
  by_cases h : q = 1
  · simpa [h,encode] using hasDerivAt_id' t
  have he := (((hasDerivAt_id' t).const_mul (1-q)).exp.sub_const 1).div_const (1-q)
  simpa [encode, h, mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm h))] using he

theorem hasD_chart {f : ℝ → ℝ} {d : ℝ} {a : Realm q} (hf : HasDerivAt f d a.val) :
    GK.HasD (chart q) classical (fun x => f x.val) (d * (1+(1-q)*a.val)) a := by
  have h := hasDerivAt_encode q (decode q a.val)
  rw [encode_decode _ _ a.property] at h
  change HasDerivAt (f ∘ encode q) _ (decode q a.val)
  exact (show HasDerivAt f d (encode q (decode q a.val)) by
    rwa [encode_decode _ _ a.property]).comp _ h

section Entropy
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Positive finite weights. Probability laws enter through explicit normalization. -/
def info (q : ℝ) (p : Pos) := (qlog q ⟨p.val⁻¹, inv_pos.mpr p.property⟩).val

def entropy (q : ℝ) (p : ι → Pos) := ∑ i, (p i).val * info q (p i)

def independent (p : ι → Pos) (r : κ → Pos) (i : ι × κ) : Pos :=
  ⟨(p i.1).val * (r i.2).val, mul_pos (p _).property (r _).property⟩

theorem entropy_eq (hq : q ≠ 1) (p : ι → Pos) (hp : ∑ i, (p i).val = 1) :
    entropy q p = (1 - ∑ i, (p i).val ^ q)/(q-1) := by
  have term (x : Pos) : x.val * info q x = (x.val - x.val^q)/(q-1) := by
    rw [info, val_log hq]
    dsimp
    rw [Real.inv_rpow x.property.le, ← Real.rpow_neg x.property.le, neg_sub,
      Real.rpow_sub_one x.property.ne', show 1-q = -(q-1) by ring]
    rw [← mul_div_assoc, div_neg, ← neg_div, mul_sub, mul_div_cancel₀ _ x.property.ne', mul_one, neg_sub]
  simp_rw [entropy,term, ← Finset.sum_div, Finset.sum_sub_distrib, hp]

theorem entropy_one (p : ι → Pos) :
    entropy 1 p = -∑ i, (p i).val * Real.log (p i).val := by
  simp [entropy, info, Real.log_inv, Finset.sum_neg_distrib]

theorem entropy_limit (p : ι → Pos) :
    Tendsto (fun q => entropy q p) (𝓝[≠] 1) (𝓝 (-∑ i, (p i).val * Real.log (p i).val)) := by
  rw [← entropy_one]
  unfold entropy
  refine tendsto_finset_sum _ (fun i _ => tendsto_const_nhds.mul ?_)
  unfold info
  rw [val_log_one]
  exact log_limit _

/-- Pseudo-additivity, including the ordinary Shannon case at q = 1. -/
theorem entropy_independent (q : ℝ) (p : ι → Pos) (r : κ → Pos)
    (hp : ∑ i, (p i).val = 1) (hr : ∑ j, (r j).val = 1) :
    entropy q (independent p r) = qsum q (entropy q p) (entropy q r) := by
  have hi (i : ι) (j : κ) :
      info q (independent p r (i,j)) = qsum q (info q (p i)) (info q (r j)) := by
    unfold info
    rw [← log_mul]
    apply congrArg (fun x => (qlog q x).val)
    exact Subtype.ext (mul_inv _ _)
  calc
    _ = (∑ i, (p i).val * info q (p i)) * (∑ j, (r j).val) +
        (∑ i, (p i).val) * (∑ j, (r j).val * info q (r j)) +
        (1-q)* (∑ i, (p i).val * info q (p i)) * (∑ j, (r j).val * info q (r j)) := by
      rw [entropy, Fintype.sum_prod_type]
      simp only [hi, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      simp only [independent, qsum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hp, hr, one_mul, mul_one]; rfl
end Entropy
end GK.Tsallis
