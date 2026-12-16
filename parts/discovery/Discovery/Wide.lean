import Discovery.Optimal

/-! Beyond the original quarter-turn range, the middle state's curvature
can be nonpositive. Pure multiplicative errors preserve this information.
A separate theorem checks what an absolute error floor destroys. -/
noncomputable section
open Real
namespace Discovery.Ring
open Jet State
variable {x K ε u : ℝ}

private theorem sign_obstruction {p q : Jet} (le : ε < 1)
    (a : p.second ≤ 0) (b : 0 < q.second) : ¬ Ambiguous ε p q := by
  rintro ⟨y,⟨f,hf,r,s,hr,hs,rfl⟩,⟨g,hg,c,d,hc,hd,h⟩⟩
  have fp := (sub_pos.mpr le).trans_le hf.2.2.1
  have gp := (sub_pos.mpr le).trans_le hg.2.2.1
  have k := congrArg Jet.second h
  simp only [scale,Jet.mul] at k
  have neg := mul_nonpos_of_nonneg_of_nonpos (mul_pos hr (sq_pos_of_pos hs)).le
    (mul_nonpos_of_nonpos_of_nonneg a fp.le)
  rw [k] at neg
  exact not_le.mpr (mul_pos (mul_pos hc (sq_pos_of_pos hd)) (mul_pos b gp)) neg

/-- The B curvature is nonpositive. A and C have positive jets in reverse order. -/
theorem wide_iff (hk : 0 < K) (lo : -1 < x) (hi : x ≤ -3/13)
    (he : 0 ≤ ε) (le : ε < 1) :
    Separates (model K x) ε ↔ stretch ε ^ 4 < (1-x)/(1+x) := by
  have p : 0 < 1-x := by linarith
  have q : 0 < 1+x := by linarith
  have r : 0 < x+3 := by linarith
  have a : Positive (model K x A) := by
    simp only [model,Positive]
    exact ⟨by positivity,by positivity,by positivity⟩
  have c : Positive (model K x C) := by
    simp only [model,Positive]
    exact ⟨by positivity,by positivity,by positivity⟩
  have b : (model K x B).second ≤ 0 := by
    simp only [model]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by norm_num)
  have ia : index (model K x A) = (x+3)/(2*(1-x)) := by
    simp only [model,index]; field_simp; ring
  have ic : index (model K x C) = (x+3)/(2*(1+x)) := by
    simp only [model,index]; field_simp; ring
  have ac : index (model K x A) ≤ index (model K x C) := by
    rw [ia,ic,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 by linarith) r.le]
  have rel : index (model K x C)/index (model K x A) = (1-x)/(1+x) := by
    rw [ia,ic]; field_simp
  have sym : Ambiguous ε (model K x C) (model K x A) ↔
      Ambiguous ε (model K x A) (model K x C) :=
    exists_congr fun _ => and_comm
  rw [three_tests, sym,ambiguous_iff he le a c ac,not_le,← rel,lt_div_iff₀ (index_pos a)]
  exact ⟨fun h => h.2.1,fun h =>
    ⟨sign_obstruction le b c.2.2,h,sign_obstruction le b a.2.2⟩⟩

/-- A finite signed-jet experiment for every fixed relative error below one.
The angle depends on ε. It is strictly short of a half-turn. -/
def wideCos (ε : ℝ) : ℝ := -(stretch ε ^ 4 + 1)/(stretch ε ^ 4 + 2)

theorem wide_spec (ε : ℝ) : -1 < wideCos ε ∧ wideCos ε < -3/13 := by
  have p : 0 ≤ stretch ε ^ 4 := by positivity
  unfold wideCos
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem wide_works (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    Separates (pulse K (arccos (wideCos ε))) ε := by
  obtain ⟨lo,hi⟩ := wide_spec ε
  rw [show pulse K (arccos (wideCos ε)) = model K (wideCos ε) from by
    funext i; rw [pulse_eq,cos_arccos lo.le (by linarith)]]
  rw [wide_iff hk lo hi.le he le,lt_div_iff₀ (show 0 < 1 + wideCos ε by linarith)]
  have p : 0 ≤ stretch ε ^ 4 := by positivity
  unfold wideCos
  field_simp [show stretch ε ^ 4 + 2 ≠ 0 by positivity]
  nlinarith

theorem halfturn_tie (K : ℝ) : pulse K π B = pulse K π C := by
  rw [pulse_eq,pulse_eq,cos_pi]
  norm_num [model]

/-- One additive error bound on each derivative. The value is exact here. -/
def FloorFits (η : ℝ) (p y : Jet) : Prop :=
  y.val = p.val ∧ |y.first-p.first| ≤ η ∧ |y.second-p.second| ≤ η

/-- A common zero-derivative record becomes admissible near π, even at
known coupling and without any gain or clock uncertainty. -/
theorem floor_collision (hk : 0 < K) (lo : -1 < x) (hi : x ≤ -3/13)
    {η : ℝ} (small : (K+5*K^2)*(1+x) ≤ η) :
    ∃ y, FloorFits η (model K x B) y ∧ FloorFits η (model K x C) y := by
  have pos : 0 < 1+x := by linarith
  have neg : 0 < 1-x := by linarith
  have t : 0 ≤ K*(1+x) := by positivity
  have v : 0 ≤ K^2*(1+x) := by positivity
  have a := mul_le_mul_of_nonneg_left (show 1-x ≤ 2 by linarith) t
  have b := mul_le_mul_of_nonneg_left (show 1-x ≤ 2 by linarith) v
  have c := mul_le_mul_of_nonneg_left (show -10 ≤ 13*x+3 by linarith)
    (show 0 ≤ K^2*(1-x)*(1+x) by positivity)
  have d := mul_le_mul_of_nonneg_left (show 13*x+3 ≤ 10 by linarith)
    (show 0 ≤ K^2*(1-x)*(1+x) by positivity)
  have g := mul_le_mul_of_nonneg_left (show x+3 ≤ 10 by linarith)
    (show 0 ≤ K^2*(1-x)*(1+x) by positivity)
  have h := mul_le_mul_of_nonneg_left (show -10 ≤ x+3 by linarith)
    (show 0 ≤ K^2*(1-x)*(1+x) by positivity)
  have l : 0 < K*(1-x)*(1+x) := by positivity
  refine ⟨⟨(1-x)/8,0,0⟩,?_⟩
  simp only [FloorFits,model,abs_le,true_and]
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩ <;> linarith
end Discovery.Ring
