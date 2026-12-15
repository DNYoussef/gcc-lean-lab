import GrossmanKatz.Fitting
import GKRelatives.Grids

/-!
# Deciding against positive mixtures from a finite experiment

A finite list of weights with nonnegative generating polynomial is a dual
certificate for any positive mixture of geometric sequences. This includes
power laws on a geometric grid and exponential responses on a uniform grid.
The error radii may depend on the sample. An exact five-point example has
strictly increasing log secants yet requires at least 10% relative error.
-/

noncomputable section
open Finset Real
namespace GK.MixtureTest

/-- We allow a zero amplitude. The remaining amplitudes are nonnegative.
Bases are strictly positive, and may equal one (a constant term). -/
def Model (y : ℕ → ℝ) : Prop :=
  ∃ (n : ℕ) (a r : Fin n → ℝ), (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < r i) ∧
    ∀ k, y k = ∑ i, a i * (r i)^k

/-- On a fixed q-grid, a sum of GK power models is a moment sequence. -/
theorem powers {q : ℝ} (hq : 0 < q) (n : ℕ) (m c : Fin n → ℝ) :
    Model (fun k => ∑ i, (uniform geometric geometric (m i) (c i)
      ⟨q^k, pow_pos hq k⟩).val) := by
  refine ⟨n, fun i => exp (c i), fun i => q ^ (m i),
    fun i => (exp_pos _).le, fun i => Real.rpow_pos_of_pos hq _, ?_⟩
  intro k
  refine sum_congr rfl fun i _ => ?_
  rw [Fit.power_model]
  change exp (c i) * (q ^ k) ^ (m i) = _
  rw [← Real.rpow_natCast_mul hq.le, mul_comm (k : ℝ), Real.rpow_mul_natCast hq.le]

/-- Uniform sampling of GK exponential responses uses the same moment test. -/
theorem exponentials (h : ℝ) (n : ℕ) (m c : Fin n → ℝ) :
    Model (fun k => ∑ i, (uniform classical geometric (m i) (c i) (h*k)).val) := by
  refine ⟨n, fun i => exp (c i), fun i => exp (m i * h),
    fun i => (exp_pos _).le, fun i => exp_pos _, ?_⟩
  intro k
  refine sum_congr rfl fun i _ => ?_
  rw [Fit.exponential_model, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

/-- A geometric mode is itself a time-scale signal, with its actual derivative. -/
theorem mode_delta {q : ℝ} (hq : 1 < q) (p : ℝ) (k : ℕ) :
    Hilger.HasDelta (Hilger.geometricGrid hq) (fun x => x ^ p)
      (((q ^ p)^ (k+1) - (q ^ p)^k) / (q^(k+1) - q^k)) (q^k) := by
  have h : 0 ≤ q := le_trans zero_le_one hq.le
  have e (j : ℕ) : (q^j)^p = (q^p)^j := by
    rw [← Real.rpow_natCast_mul h, mul_comm (j : ℝ), Real.rpow_mul_natCast h]
  have a := Hilger.geometric_delta hq (fun x => x ^ p) k
  rw [Jackson.D, ← pow_succ', e, e] at a
  exact a

variable {y : ℕ → ℝ}

/-- Positivity of the functional, for any finite set of exponents. -/
theorem positive (hy : Model y) (s : Finset ℕ) (b : ℕ → ℝ)
    (hb : ∀ r : ℝ, 0 < r → 0 ≤ ∑ k ∈ s, b k * r^k) :
    0 ≤ ∑ k ∈ s, b k * y k := by
  obtain ⟨n,a,r,ha,hr,h⟩ := hy
  simp_rw [h, mul_sum]
  rw [sum_comm]
  refine sum_nonneg fun i _ => ?_
  have u := mul_nonneg (ha i) (hb (r i) (hr i))
  rw [mul_sum] at u
  exact le_trans u (sum_le_sum fun k _ => by exact le_of_eq (by ring))

/-- If zero is outside the error interval in this direction, no mixture fits. -/
theorem robust (hy : Model y) (s : Finset ℕ) (b data err : ℕ → ℝ)
    (hb : ∀ r : ℝ, 0 < r → 0 ≤ ∑ k ∈ s, b k * r^k)
    (he : ∀ k ∈ s, |y k - data k| ≤ err k) :
    0 ≤ (∑ k ∈ s, b k * data k) + ∑ k ∈ s, |b k| * err k := by
  refine (positive hy s b hb).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have h := mul_le_mul_of_nonneg_left (he k hk) (abs_nonneg (b k))
  rw [← abs_mul] at h
  linarith [(le_abs_self _).trans h]

/-- Synthetic measurements at x = 1,3,9,27,81 or t = 0,1,2,3,4. -/
def data : ℕ → ℝ
  | 0 => 41
  | 1 => 55/9
  | 2 => 1
  | 3 => 55/81
  | 4 => 41/81
  | _ => 0

/-- Coefficients of ((z-1)(9z-1))². -/
def witness : ℕ → ℝ
  | 0 => 1
  | 1 => -20
  | 2 => 118
  | 3 => -180
  | 4 => 81
  | _ => 0

theorem witness_square (r : ℝ) :
    ∑ k ∈ range 5, witness k * r^k = ((r-1)*(9*r-1))^2 := by
  norm_num [sum_range_succ, witness]
  ring

theorem passes_local : (∀ k : ℕ, k < 4 → 0 < data (k+1) ∧ data (k+1) < data k) ∧
    ∀ k : ℕ, k < 3 → data (k+1)^2 < data k * data (k+2) := by
  constructor <;> intro k hk <;> interval_cases k <;> norm_num [data]

def Fits (ε : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ k ∈ range 5, |u k - data k| ≤ ε * data k

theorem necessary (hy : Model y) {ε : ℝ} (hf : Fits ε y) : 1/10 ≤ ε := by
  have b := robust hy (range 5) witness data (fun k => ε * data k)
    (fun r _ => by rw [witness_square]; exact sq_nonneg _) hf
  norm_num [sum_range_succ, witness, data] at b
  linarith

/-- At exactly 10%, the two bases 1/9 and 1 suffice. -/
def boundary (k : ℕ) := (891/20 : ℝ) * (1/9 : ℝ)^k + 11/20

theorem boundary_model : Model boundary := by
  refine ⟨2, fun i => if i = 0 then 891/20 else 11/20,
    fun i => if i = 0 then 1/9 else 1, ?_, ?_, ?_⟩
  · intro i; dsimp; split <;> norm_num
  · intro i; dsimp; split <;> norm_num
  · intro k
    norm_num [Fin.sum_univ_two, boundary]

theorem threshold (ε : ℝ) : (∃ u, Model u ∧ Fits ε u) ↔ 1/10 ≤ ε := by
  constructor
  · rintro ⟨u, hu, hf⟩
    exact necessary hu hf
  · intro h
    refine ⟨boundary, boundary_model, ?_⟩
    intro k hk
    rw [mem_range] at hk
    interval_cases k <;> rw [abs_le] <;> norm_num [boundary, data] <;> constructor <;> linarith


/-- The same obstruction works for a continuous spectrum. Integrability
is required only at the finitely many tested indices. -/
theorem integral_positive {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (a r : Ω → ℝ) (s : Finset ℕ) (b : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 < r i)
    (hi : ∀ k ∈ s, MeasureTheory.Integrable (fun i => a i * r i ^ k) μ)
    (hb : ∀ z : ℝ, 0 < z → 0 ≤ ∑ k ∈ s, b k * z^k) :
    0 ≤ ∑ k ∈ s, b k * (∫ i, a i * r i ^ k ∂μ) := by
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_finset_sum s (fun k hk => (hi k hk).const_mul (b k))]
  apply MeasureTheory.integral_nonneg
  intro i
  have ht := mul_nonneg (ha i) (hb _ (hr i))
  rw [mul_sum] at ht
  exact ht.trans (sum_le_sum fun k _ => le_of_eq (by ring))

/-- One negative witness rules out a whole interval of candidate readings,
even when positivity was obtained without a spectral decomposition. -/
theorem from_witness {ε : ℝ} (hf : Fits ε y)
    (h : 0 ≤ ∑ k ∈ range 5, witness k * y k) : 1/10 ≤ ε := by
  have h0 := (abs_le.mp (hf 0 (by decide))).2
  have h1 := (abs_le.mp (hf 1 (by decide))).1
  have h2 := (abs_le.mp (hf 2 (by decide))).2
  have h3 := (abs_le.mp (hf 3 (by decide))).1
  have h4 := (abs_le.mp (hf 4 (by decide))).2
  norm_num [sum_range_succ, data, witness] at h0 h1 h2 h3 h4 h
  linarith

/-- Let x_i be the state after i equal steps of a self-adjoint evolution.
The scalar correlation measured against the initial state is y_i. Self-adjointness
moves one step across the pairing. The squared-filter identity then bypasses the
spectral theorem, even for negative eigenvalues. -/
theorem autocorrelation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    (x : ℕ → V) (hs : ∀ i j, B (x (i+1)) (x j) = B (x i) (x (j+1))) :
    0 ≤ ∑ k ∈ range 5, witness k * B (x 0) (x k) := by
  have h := hB (x 0 - (10 : ℝ) • x 1 + (9 : ℝ) • x 2)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h
  have e : ∀ i j, B (x i) (x j) = B (x 0) (x (j+i)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro j
      rw [hs, ih, show j+1+i=j+i.succ by omega]
  have a (j : ℕ) := e 1 j
  have b (j : ℕ) := e 2 j
  norm_num [sum_range_succ, witness, a, b] at h ⊢
  linarith

end GK.MixtureTest
