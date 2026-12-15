import CrossMath.Endpoints

/-!
# The same twelve coordinates with two different mechanical constraints

We use Euclidean squared lengths in the source coordinates. A bar of
squared length two is an edge of one in the source's FCC convention.
The disjointness statement concerns round spheres centered at the sites.
-/
noncomputable section
namespace Observations.Motion
open CrossMath.Rigidity CrossMath.Struts Real
set_option maxHeartbeats 8000000

def edgeD (x : ℝ) := 3+x^2
def shellD (x : ℝ) := (4+(x+1)^2)/2

theorem edge_pos (x : ℝ) : 0 < edgeD x := by unfold edgeD; positivity
theorem shell_pos (x : ℝ) : 0 < shellD x := by unfold shellD; positivity

def pose (d : ℝ → ℝ) (x : ℝ) := rescale (frame x) (1/√(d x)) 0
theorem smooth_path (d : ℝ → ℝ) (hd : Continuous d) (hp : ∀ x, 0 < d x) :
    Continuous (pose d) := by
  have hc : Continuous (fun x => 1 / √(d x)) :=
    continuous_const.div hd.sqrt (fun x => (sqrt_pos.mpr (hp x)).ne')
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_const.add
  apply hc.mul
  fin_cases i <;> fin_cases j <;> simp [frame,Matrix.cons_val] <;> fun_prop

theorem paths : Continuous (pose edgeD) ∧ Continuous (pose shellD) := by
  exact ⟨smooth_path _ (by unfold edgeD; fun_prop) edge_pos,
    smooth_path _ (by unfold shellD; fun_prop) shell_pos⟩

theorem start : pose edgeD 1 = vectorEq ∧ pose shellD 1 = vectorEq := by
  rw [fcc_match]
  have he : √(edgeD 1) = 2 := by
    rw [show edgeD 1 = 2^2 by norm_num [edgeD], Real.sqrt_sq (by norm_num)]
  have hs : shellD 1 = edgeD 1 := by norm_num [edgeD,shellD]
  unfold pose
  rw [hs,he]
  simp

theorem finish : pose edgeD (√5) = regular := by
  have eq : 2*goldenRatio-1 = √5 := by unfold goldenRatio; ring
  have hf : 1 / √(edgeD (√5)) = CrossMath.Icosa.scale/2 := by
    have he : edgeD (√5) = 2^2*2 := by norm_num [edgeD]
    rw [he,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    unfold CrossMath.Icosa.scale
    have h : √2 ≠ 0 := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [ico_match,eq,pose,hf]

theorem distance (d : ℝ → ℝ) {x : ℝ} (hd : 0 < d x) (i j : Fin 12) :
    lengthSq (pose d x) i j = lengthSq (frame x) i j / d x := by
  rw [lengthSq,lengthSq,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [pose,rescale,Pi.zero_apply,zero_add,← mul_sub,mul_pow,div_pow,one_pow,
    Real.sq_sqrt hd.le]
  ring

theorem bars24 (x : ℝ) (k : Fin 24) :
    lengthSq (pose edgeD x) (unbraced k).1 (unbraced k).2 = 2 := by
  rw [distance _ (edge_pos x),div_eq_iff (edge_pos x).ne']
  rw [lengthSq,Fin.sum_univ_three]
  fin_cases k
  · change (0 - 2)^2 + (2 - (x+1))^2 + ((x+1) - 0)^2 = 2 * (3+x^2)
    ring
  · change (0 - 2)^2 + (2 - (x+1))^2 + ((-(x+1)) - 0)^2 = 2 * (3+x^2)
    ring
  · change (0 - 2)^2 + ((-2) - (-(x+1)))^2 + ((x+1) - 0)^2 = 2 * (3+x^2)
    ring
  · change (0 - 2)^2 + ((-2) - (-(x+1)))^2 + ((-(x+1)) - 0)^2 = 2 * (3+x^2)
    ring
  · change (0 - (-2))^2 + (2 - (x+1))^2 + ((x+1) - 0)^2 = 2 * (3+x^2)
    ring
  · change (0 - (-2))^2 + (2 - (x+1))^2 + ((-(x+1)) - 0)^2 = 2 * (3+x^2)
    ring
  · change (0 - (-2))^2 + ((-2) - (-(x+1)))^2 + ((x+1) - 0)^2 = 2 * (3+x^2)
    ring
  · change (0 - (-2))^2 + ((-2) - (-(x+1)))^2 + ((-(x+1)) - 0)^2 = 2 * (3+x^2)
    ring
  · change (2 - (x+1))^2 + ((x+1) - 0)^2 + (0 - 2)^2 = 2 * (3+x^2)
    ring
  · change (2 - (x+1))^2 + ((x+1) - 0)^2 + (0 - (-2))^2 = 2 * (3+x^2)
    ring
  · change (2 - (x+1))^2 + ((-(x+1)) - 0)^2 + (0 - 2)^2 = 2 * (3+x^2)
    ring
  · change (2 - (x+1))^2 + ((-(x+1)) - 0)^2 + (0 - (-2))^2 = 2 * (3+x^2)
    ring
  · change ((-2) - (-(x+1)))^2 + ((x+1) - 0)^2 + (0 - 2)^2 = 2 * (3+x^2)
    ring
  · change ((-2) - (-(x+1)))^2 + ((x+1) - 0)^2 + (0 - (-2))^2 = 2 * (3+x^2)
    ring
  · change ((-2) - (-(x+1)))^2 + ((-(x+1)) - 0)^2 + (0 - 2)^2 = 2 * (3+x^2)
    ring
  · change ((-2) - (-(x+1)))^2 + ((-(x+1)) - 0)^2 + (0 - (-2))^2 = 2 * (3+x^2)
    ring
  · change (0 - (x+1))^2 + (2 - 0)^2 + ((x+1) - 2)^2 = 2 * (3+x^2)
    ring
  · change (0 - (x+1))^2 + (2 - 0)^2 + ((-(x+1)) - (-2))^2 = 2 * (3+x^2)
    ring
  · change (0 - (x+1))^2 + ((-2) - 0)^2 + ((x+1) - 2)^2 = 2 * (3+x^2)
    ring
  · change (0 - (x+1))^2 + ((-2) - 0)^2 + ((-(x+1)) - (-2))^2 = 2 * (3+x^2)
    ring
  · change (0 - (-(x+1)))^2 + (2 - 0)^2 + ((x+1) - 2)^2 = 2 * (3+x^2)
    ring
  · change (0 - (-(x+1)))^2 + (2 - 0)^2 + ((-(x+1)) - (-2))^2 = 2 * (3+x^2)
    ring
  · change (0 - (-(x+1)))^2 + ((-2) - 0)^2 + ((x+1) - 2)^2 = 2 * (3+x^2)
    ring
  · change (0 - (-(x+1)))^2 + ((-2) - 0)^2 + ((-(x+1)) - (-2))^2 = 2 * (3+x^2)
    ring

theorem diagonal (x : ℝ) (k : Fin 6) :
    lengthSq (pose edgeD x) (bars (Fin.natAdd 24 k)).1 (bars (Fin.natAdd 24 k)).2 =
      16 / edgeD x := by
  rw [distance _ (edge_pos x)]
  rw [lengthSq,Fin.sum_univ_three]
  apply congrArg (fun z => z / edgeD x)
  fin_cases k
  · change (0 - 0)^2 + (2 - (-2))^2 + ((x+1) - (x+1))^2 = 16
    ring
  · change (0 - 0)^2 + (2 - (-2))^2 + ((-(x+1)) - (-(x+1)))^2 = 16
    ring
  · change (2 - (-2))^2 + ((x+1) - (x+1))^2 + (0 - 0)^2 = 16
    ring
  · change (2 - (-2))^2 + ((-(x+1)) - (-(x+1)))^2 + (0 - 0)^2 = 16
    ring
  · change ((x+1) - (x+1))^2 + (0 - 0)^2 + (2 - (-2))^2 = 16
    ring
  · change ((-(x+1)) - (-(x+1)))^2 + (0 - 0)^2 + (2 - (-2))^2 = 16
    ring

theorem diagonal_moves {x y : ℝ} (hx : 1 ≤ x) (hy : x < y) :
    16 / edgeD y < 16 / edgeD x := by
  apply div_lt_div_of_pos_left (by norm_num) (edge_pos x)
  unfold edgeD
  nlinarith

def radiusSq (u : Sites 12 3) (i : Fin 12) := ∑ k, u i k ^ 2

theorem radius (d : ℝ → ℝ) {x : ℝ} (hd : 0 < d x) (i : Fin 12) :
    radiusSq (pose d x) i = 2*shellD x / d x := by
  simp only [radiusSq,pose,rescale,Pi.zero_apply,zero_add,mul_pow,div_pow,
    Real.sq_sqrt hd.le,← Finset.mul_sum]
  fin_cases i <;> norm_num [Fin.sum_univ_three,frame,shellD,Matrix.cons_val,Matrix.cons_val_two] <;> ring

theorem deficit (x : ℝ) (i : Fin 12) :
    2 - radiusSq (pose edgeD x) i = (x-1)^2 / edgeD x := by
  rw [radius _ (edge_pos x)]
  have h := (edge_pos x).ne'
  field_simp
  unfold shellD edgeD
  ring

theorem obstruction {x : ℝ} (hx : 1 < x) (i : Fin 12) :
    radiusSq (pose edgeD x) i < 2 := by
  apply sub_pos.mp
  rw [deficit]
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hx)) (edge_pos x)

theorem sphere (x : ℝ) (i : Fin 12) : radiusSq (pose shellD x) i = 2 := by
  rw [radius _ (shell_pos x),mul_div_cancel_right₀ _ (shell_pos x).ne']

/-- All 66 pairs. This calculation keeps the full interval of parameter values. -/
theorem raw_bound {x : ℝ} (hx : 1 ≤ x) (ht : x ≤ √5) (i j : Fin 12) (hij : i < j) :
    2 * edgeD x ≤ lengthSq (frame x) i j := by
  have hu : x^2 ≤ 5 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  rw [lengthSq,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ (0 - 0)^2 + (2 - 2)^2 + ((x+1) - (-(x+1)))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - 0)^2 + (2 - (-2))^2 + ((x+1) - (x+1))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - 0)^2 + (2 - (-2))^2 + ((x+1) - (-(x+1)))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - 2)^2 + (2 - (x+1))^2 + ((x+1) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - 2)^2 + (2 - (-(x+1)))^2 + ((x+1) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-2))^2 + (2 - (x+1))^2 + ((x+1) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-2))^2 + (2 - (-(x+1)))^2 + ((x+1) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (x+1))^2 + (2 - 0)^2 + ((x+1) - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (x+1))^2 + (2 - 0)^2 + ((x+1) - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-(x+1)))^2 + (2 - 0)^2 + ((x+1) - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-(x+1)))^2 + (2 - 0)^2 + ((x+1) - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ (0 - 0)^2 + (2 - (-2))^2 + ((-(x+1)) - (x+1))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - 0)^2 + (2 - (-2))^2 + ((-(x+1)) - (-(x+1)))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - 2)^2 + (2 - (x+1))^2 + ((-(x+1)) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - 2)^2 + (2 - (-(x+1)))^2 + ((-(x+1)) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-2))^2 + (2 - (x+1))^2 + ((-(x+1)) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-2))^2 + (2 - (-(x+1)))^2 + ((-(x+1)) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (x+1))^2 + (2 - 0)^2 + ((-(x+1)) - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (x+1))^2 + (2 - 0)^2 + ((-(x+1)) - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-(x+1)))^2 + (2 - 0)^2 + ((-(x+1)) - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-(x+1)))^2 + (2 - 0)^2 + ((-(x+1)) - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ (0 - 0)^2 + ((-2) - (-2))^2 + ((x+1) - (-(x+1)))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - 2)^2 + ((-2) - (x+1))^2 + ((x+1) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - 2)^2 + ((-2) - (-(x+1)))^2 + ((x+1) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-2))^2 + ((-2) - (x+1))^2 + ((x+1) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-2))^2 + ((-2) - (-(x+1)))^2 + ((x+1) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (x+1))^2 + ((-2) - 0)^2 + ((x+1) - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (x+1))^2 + ((-2) - 0)^2 + ((x+1) - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-(x+1)))^2 + ((-2) - 0)^2 + ((x+1) - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-(x+1)))^2 + ((-2) - 0)^2 + ((x+1) - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ (0 - 2)^2 + ((-2) - (x+1))^2 + ((-(x+1)) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - 2)^2 + ((-2) - (-(x+1)))^2 + ((-(x+1)) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-2))^2 + ((-2) - (x+1))^2 + ((-(x+1)) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-2))^2 + ((-2) - (-(x+1)))^2 + ((-(x+1)) - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (x+1))^2 + ((-2) - 0)^2 + ((-(x+1)) - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (x+1))^2 + ((-2) - 0)^2 + ((-(x+1)) - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-(x+1)))^2 + ((-2) - 0)^2 + ((-(x+1)) - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (0 - (-(x+1)))^2 + ((-2) - 0)^2 + ((-(x+1)) - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ (2 - 2)^2 + ((x+1) - (-(x+1)))^2 + (0 - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (-2))^2 + ((x+1) - (x+1))^2 + (0 - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (-2))^2 + ((x+1) - (-(x+1)))^2 + (0 - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (x+1))^2 + ((x+1) - 0)^2 + (0 - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (x+1))^2 + ((x+1) - 0)^2 + (0 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (-(x+1)))^2 + ((x+1) - 0)^2 + (0 - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (-(x+1)))^2 + ((x+1) - 0)^2 + (0 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ (2 - (-2))^2 + ((-(x+1)) - (x+1))^2 + (0 - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (-2))^2 + ((-(x+1)) - (-(x+1)))^2 + (0 - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (x+1))^2 + ((-(x+1)) - 0)^2 + (0 - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (x+1))^2 + ((-(x+1)) - 0)^2 + (0 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (-(x+1)))^2 + ((-(x+1)) - 0)^2 + (0 - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ (2 - (-(x+1)))^2 + ((-(x+1)) - 0)^2 + (0 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ ((-2) - (-2))^2 + ((x+1) - (-(x+1)))^2 + (0 - 0)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ ((-2) - (x+1))^2 + ((x+1) - 0)^2 + (0 - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ ((-2) - (x+1))^2 + ((x+1) - 0)^2 + (0 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ ((-2) - (-(x+1)))^2 + ((x+1) - 0)^2 + (0 - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ ((-2) - (-(x+1)))^2 + ((x+1) - 0)^2 + (0 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ ((-2) - (x+1))^2 + ((-(x+1)) - 0)^2 + (0 - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ ((-2) - (x+1))^2 + ((-(x+1)) - 0)^2 + (0 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ ((-2) - (-(x+1)))^2 + ((-(x+1)) - 0)^2 + (0 - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ ((-2) - (-(x+1)))^2 + ((-(x+1)) - 0)^2 + (0 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ ((x+1) - (x+1))^2 + (0 - 0)^2 + (2 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ ((x+1) - (-(x+1)))^2 + (0 - 0)^2 + (2 - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ ((x+1) - (-(x+1)))^2 + (0 - 0)^2 + (2 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ ((x+1) - (-(x+1)))^2 + (0 - 0)^2 + ((-2) - 2)^2
    linarith only [hu,hx,sq_nonneg x]
  · change 2 * (3+x^2) ≤ ((x+1) - (-(x+1)))^2 + (0 - 0)^2 + ((-2) - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · change 2 * (3+x^2) ≤ ((-(x+1)) - (-(x+1)))^2 + (0 - 0)^2 + (2 - (-2))^2
    linarith only [hu,hx,sq_nonneg x]
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)
  · exact False.elim (by revert hij; decide)

theorem separation {x : ℝ} (hx : 1 ≤ x) (ht : x ≤ √5) (i j : Fin 12) (hij : i < j) :
    2 ≤ lengthSq (pose edgeD x) i j ∧ 2 ≤ lengthSq (pose shellD x) i j := by
  rw [distance _ (edge_pos x),distance _ (shell_pos x),
      le_div_iff₀ (edge_pos x),le_div_iff₀ (shell_pos x)]
  have r := raw_bound hx ht i j hij
  refine ⟨r,le_trans ?_ r⟩
  unfold shellD edgeD
  nlinarith [sq_nonneg (x-1)]

/-- On the fixed central shell every original edge opens by the same
squared length increment. This increment is second order at x = 1. -/
theorem opens (x : ℝ) (k : Fin 24) :
    lengthSq (pose shellD x) (unbraced k).1 (unbraced k).2 - 2 =
      (x-1)^2 / shellD x := by
  have e := bars24 x k
  rw [distance _ (edge_pos x), div_eq_iff (edge_pos x).ne'] at e
  rw [distance _ (shell_pos x),e]
  have h := (shell_pos x).ne'
  field_simp
  unfold edgeD shellD
  ring

theorem same_shape (x : ℝ) :
    pose shellD x = rescale (pose edgeD x) (√(edgeD x) / √(shellD x)) 0 := by
  have u := (sqrt_pos.mpr (edge_pos x)).ne'
  have v := (sqrt_pos.mpr (shell_pos x)).ne'
  funext i k
  simp only [pose,rescale,Pi.zero_apply,zero_add]
  field_simp <;> ring

theorem shell_finish :
    pose shellD (√5) = rescale regular (√(edgeD (√5)) / √(shellD (√5))) 0 := by
  rw [same_shape,finish]

end Observations.Motion
