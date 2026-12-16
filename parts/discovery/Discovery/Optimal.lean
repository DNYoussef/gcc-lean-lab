import Discovery.Calibration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! A sharp single-site design criterion for the three specified states.
The cosine domain 0 ≤ x < 1 corresponds to 0 < u ≤ π/2 for a forward pulse.
The same criterion applies to any real angle with cosine in this interval. -/
noncomputable section
open Real
namespace Discovery.Ring
open State Jet

def up (x : ℝ) := (1+x)/(1-x)
def down (x : ℝ) := 4*(x+3)/(13*x+3)
def margin (x : ℝ) := min (up x) (down x)
def best : ℝ := (3*√33-12)/17
def bestAngle : ℝ := arccos best

def Separates (v : State → Jet) (ε : ℝ) :=
  ∀ i j, i ≠ j → ¬ Ambiguous ε (v i) (v j)

variable {K x y u ε : ℝ}

theorem model_pos (hk : 0 < K) (lo : 0 ≤ x) (lt : x < 1) (i : State) :
    Positive (model K x i) := by
  have p := sub_pos.mpr lt
  cases i <;> simp only [model,Positive] <;>
    exact ⟨by positivity,by positivity,by positivity⟩

theorem indices (hk : 0 < K) (lo : 0 ≤ x) (lt : x < 1) :
    index (model K x A) = (x+3)/(2*(1-x)) ∧
    index (model K x B) = (13*x+3)/(8*(1+x)) ∧
    index (model K x C) = (x+3)/(2*(1+x)) := by
  have p := sub_pos.mpr lt
  have q : 0 < 1+x := by linarith
  simp only [model,index]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

/-- Three unordered pairs exhaust this catalogue. -/
theorem three_tests (v : State → Jet) :
    Separates v ε ↔ ¬Ambiguous ε (v B) (v C) ∧
      ¬Ambiguous ε (v C) (v A) ∧ ¬Ambiguous ε (v B) (v A) := by
  have sym {a b : Jet} (h : Ambiguous ε a b) : Ambiguous ε b a := by
    obtain ⟨y,p,q⟩ := h
    exact ⟨y,q,p⟩
  constructor
  · exact fun h => ⟨h B C (by decide),h C A (by decide),h B A (by decide)⟩
  · rintro ⟨bc,ca,ba⟩ i j ne h
    cases i <;> cases j <;> first | exact ne rfl | exact bc h | exact ca h | exact ba h | exact bc (sym h) | exact ca (sym h) | exact ba (sym h)

/-- The observable adjacent ratios are in opposite monotonic order. -/
theorem separation_iff (hk : 0 < K) (lo : 0 ≤ x) (lt : x < 1)
    (he : 0 ≤ ε) (le : ε < 1) :
    Separates (model K x) ε ↔ stretch ε ^ 4 < margin x := by
  obtain ⟨a,b,c⟩ := indices hk lo lt
  have p := sub_pos.mpr lt
  have q : 0 < 1+x := by linarith
  have w : 0 < 13*x+3 := by linarith
  have l : 0 < x+3 := by linarith
  have r₁ : index (model K x C) / index (model K x B) = down x := by
    rw [b,c,down]; field_simp; ring
  have r₂ : index (model K x A) / index (model K x C) = up x := by
    rw [a,c,up]; field_simp
  have pos := model_pos hk lo lt
  have bp := index_pos (pos B)
  have cp := index_pos (pos C)
  have bc : index (model K x B) ≤ index (model K x C) := by
    rw [b,c,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg p.le q.le]
  have ca : index (model K x C) ≤ index (model K x A) := by
    rw [c,a,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [three_tests,ambiguous_iff he le (pos B) (pos C) bc,
    ambiguous_iff he le (pos C) (pos A) ca,ambiguous_iff he le (pos B) (pos A) (bc.trans ca),
    margin,lt_min_iff,← r₁,← r₂,lt_div_iff₀ cp,lt_div_iff₀ bp,not_le,not_le,not_le]
  exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le ca⟩⟩

theorem pulse_iff (hk : 0 < K) (lo : 0 ≤ cos u) (lt : cos u < 1)
    (he : 0 ≤ ε) (le : ε < 1) :
    Separates (pulse K u) ε ↔ stretch ε ^ 4 < margin (cos u) := by
  rw [show pulse K u = model K (cos u) from funext (pulse_eq K u)]
  exact separation_iff hk lo lt he le

theorem best_spec : 0 < best ∧ best < 1 ∧ 17*best^2+24*best = 9 := by
  have a := sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  have b := sqrt_nonneg (33:ℝ)
  unfold best
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem equal_at_best : up best = down best := by
  obtain ⟨a,b,c⟩ := best_spec
  rw [up,down,div_eq_div_iff (sub_pos.mpr b).ne' (by positivity)]
  linarith

theorem best_cos : cos bestAngle = best :=
  cos_arccos (by linarith [best_spec.1]) best_spec.2.1.le

theorem strict_max (lo : 0 ≤ x) (lt : x < 1) (ne : x ≠ best) :
    margin x < margin best := by
  obtain ⟨a,b,_⟩ := best_spec
  unfold margin
  rcases lt_or_gt_of_ne ne with h|h
  · rw [← equal_at_best,min_self]
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [up,up,div_lt_div_iff₀ (sub_pos.mpr lt) (sub_pos.mpr b)]
    linarith
  · rw [equal_at_best,min_self]
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [down,down,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- Existence of ANY successful pulse in the stated range is equivalent to
success of the explicit best pulse. The left side is the full raw-data test. -/
theorem optimal (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    (∃ u, 0 ≤ cos u ∧ cos u < 1 ∧ Separates (pulse K u) ε) ↔
      Separates (pulse K bestAngle) ε := by
  have lo : 0 ≤ cos bestAngle := by rw [best_cos]; exact best_spec.1.le
  have hi : cos bestAngle < 1 := by rw [best_cos]; exact best_spec.2.1
  constructor
  · rintro ⟨u,l,h,s⟩
    have q := (pulse_iff hk l h he le).mp s
    rw [pulse_iff hk lo hi he le,best_cos]
    by_cases eq : cos u = best
    · rwa [eq] at q
    exact q.trans (strict_max l h eq)
  · exact fun h => ⟨_,lo,hi,h⟩

theorem best_threshold (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    Separates (pulse K bestAngle) ε ↔ stretch ε ^ 4 < (1+best)/(1-best) := by
  rw [pulse_iff hk (by rw [best_cos]; exact best_spec.1.le)
    (by rw [best_cos]; exact best_spec.2.1) he le,best_cos,margin,← equal_at_best,min_self]
  rfl

/-- Exact rational brackets for the optimal relative error, without floating point. -/
theorem certified_bracket (hk : 0 < K) :
    Separates (pulse K bestAngle) (7937/100000) ∧
      ¬ ∃ u, 0 ≤ cos u ∧ cos u < 1 ∧ Separates (pulse K u) (7938/100000) := by
  obtain ⟨a,b,c⟩ := best_spec
  rw [optimal hk (by norm_num) (by norm_num),best_threshold hk (by norm_num) (by norm_num),
    best_threshold hk (by norm_num) (by norm_num),not_lt,
    lt_div_iff₀ (sub_pos.mpr b),div_le_iff₀ (sub_pos.mpr b)]
  have l : 307863/1000000 < best := by nlinarith
  have u : best < 307865/1000000 := by nlinarith
  norm_num [stretch]
  constructor <;> linarith
end Discovery.Ring
