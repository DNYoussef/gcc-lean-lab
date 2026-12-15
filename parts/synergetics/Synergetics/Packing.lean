import Synergetics.Distance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# FCC as a Euclidean sphere packing

Raw Cartesian lattice spacing is used throughout. The previous distance
normalization divides squared lengths by two. The open balls have radius
√2/2. The contact count is local to the exhibited packing.
-/
set_option autoImplicit false
namespace Synergetics.Packing

open Lattice Set MeasureTheory
noncomputable section

/-- Integer squared norm in any finite dimension. -/
def sqNorm {n : ℕ} (p : Fin n → ℤ) : ℤ := ∑ i, (p i)^2

/-- Euclidean space here uses the 2-norm, including for the 3D model. -/
def center {n : ℕ} (p : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i => (p i : ℝ)

theorem sqNorm_nonneg {n : ℕ} (p : Fin n → ℤ) : 0 ≤ sqNorm p :=
  Finset.sum_nonneg fun i _ => sq_nonneg (p i)

theorem coordinate_le {n : ℕ} (p : Fin n → ℤ) (i : Fin n) : (p i)^2 ≤ sqNorm p :=
  Finset.single_le_sum (f := fun j => (p j)^2)
    (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)

theorem center_dist {n : ℕ} (p q : Fin n → ℤ) :
    dist (center p) (center q) = Real.sqrt (sqNorm (q-p) : ℝ) := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  congr 1
  simp only [sqNorm, Int.cast_sum, Int.cast_pow, Pi.sub_apply, Int.cast_sub, Real.dist_eq, sq_abs]
  rfl

/-- Every nonzero integer vector of even coordinate sum has squared norm
at least two. The parity of an integer and its square is the same. -/
theorem even_sum_minimum {n : ℕ} (p : Fin n → ℤ)
    (hs : 2 ∣ ∑ i, p i) (hne : p ≠ 0) : 2 ≤ sqNorm p := by
  have h : 2 ∣ ∑ i, ((p i)^2 - p i) := by
    apply Finset.dvd_sum
    intro i _
    rw [show (p i)^2-p i = (p i-1)*((p i-1)+1) by ring]
    exact even_iff_two_dvd.mp (Int.even_mul_succ_self _)
  rw [Finset.sum_sub_distrib] at h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change p i ≠ 0 at hi
  have pos := sq_pos_of_ne_zero hi
  have le := coordinate_le p i
  unfold sqNorm at *
  omega

theorem fcc_minimum {p q : Site} (hp : fcc p) (hq : fcc q) (hne : p ≠ q) :
    Real.sqrt 2 ≤ dist (center p) (center q) := by
  have hs := fcc_sub hq hp
  have h := even_sum_minimum (q-p) (by rw [Fin.sum_univ_three]; exact hs)
    (sub_ne_zero.mpr (Ne.symm hne))
  rw [center_dist]
  exact Real.sqrt_le_sqrt (by exact_mod_cast h)

def radius : ℝ := Real.sqrt 2 / 2

theorem radius_pos : 0 < radius := by
  unfold radius
  positivity

theorem fcc_packing {p q : Site} (hp : fcc p) (hq : fcc q) (hne : p ≠ q) :
    Disjoint (Metric.ball (center p) radius) (Metric.ball (center q) radius) := by
  apply Metric.ball_disjoint_ball
  rw [radius, add_halves]
  exact fcc_minimum hp hq hne

theorem fcc_contact_iff (p q : Site) :
    dist (center p) (center q) = 2*radius ↔ q-p ∈ shell 1 := by
  rw [center_dist, radius, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sqrt_inj (by exact_mod_cast sqNorm_nonneg (q-p)) (by norm_num),
    first_shell, sqNorm, Fin.sum_univ_three]
  norm_cast

theorem fcc_contact_normalized (p q : Site) :
    dist (center p) (center q) = 2*radius ↔ edgeSq (embed p) (embed q) = 1 :=
  (fcc_contact_iff p q).trans (neighbor_iff p q)

/-- Count all contacts at every occupied site by translating the first shell. -/
theorem fcc_contacts {p : Site} (hp : fcc p) :
    {q : Site | fcc q ∧ dist (center p) (center q) = 2*radius}.ncard = 12 := by
  have h : {q : Site | fcc q ∧ dist (center p) (center q) = 2*radius} =
      (fun z => z + p) '' shell 1 := by
    ext q
    rw [mem_setOf_eq, fcc_contact_iff]
    constructor
    · exact fun hq => ⟨q-p,hq.2,sub_add_cancel _ _⟩
    rintro ⟨z,hz,rfl⟩
    have hf := hz.1
    refine ⟨?_, by simpa using hz⟩
    simp only [fcc, Pi.add_apply] at hp hf ⊢
    omega
  rw [h, ncard_image_of_injective _ (fun _ _ he => add_right_cancel he),
    shell_count (by decide : 0 < 1)]
  decide

/-- The three primitive columns are (0,1,1), (1,0,1) and (1,1,0). -/
def primitive : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,1; 1,0,1; 1,1,0]

def combine (u : Site) : Site := ![u 1+u 2, u 0+u 2, u 0+u 1]

theorem primitive_det : primitive.det = 2 := by
  norm_num [primitive, Matrix.det_fin_three, Matrix.cons_val_two]

theorem combine_mem (u : Site) : fcc (combine u) := by
  change 2 ∣ (u 1 + u 2) + (u 0 + u 2) + (u 0 + u 1)
  omega

theorem combine_embed (u : Site) : primitive.toLin' (embed u) = embed (combine u) := by
  rw [Matrix.toLin'_apply]
  ext i
  fin_cases i <;>
    simp [primitive, Matrix.mulVec, dotProduct, Fin.sum_univ_three, embed, combine,
      Matrix.cons_val_two]

theorem fcc_coordinates (p : Site) : fcc p ↔ ∃! u, combine u = p := by
  constructor
  · intro hp
    unfold fcc at hp
    let s := (p 0 + p 1 + p 2) / 2
    refine ⟨fun i => s - p i, ?_, ?_⟩
    · apply site_ext
      all_goals simp [combine, Matrix.cons_val_two, s]; omega
    · intro u h
      have x : u 1 + u 2 = p 0 := congrFun h 0
      have y : u 0 + u 2 = p 1 := congrFun h 1
      have z : u 0 + u 1 = p 2 := congrFun h 2
      unfold s
      apply site_ext <;> omega
  · rintro ⟨u,rfl,_⟩
    exact combine_mem u

/-- The linear image of a half-open unit cube gives a unique cell at
boundary points as well as in the interior. -/
def unitBox : Set Point := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1
def cell : Set Point := primitive.toLin' '' unitBox

private theorem box_floor (x : Point) (u : Site) :
    x - embed u ∈ unitBox ↔ (fun i => ⌊x i⌋) = u := by
  simp only [unitBox, Set.mem_pi, Set.mem_univ, forall_const, Pi.sub_apply, embed,
    ← Int.floor_eq_zero_iff, Int.floor_sub_intCast, sub_eq_zero]
  exact funext_iff.symm

/-- Every Cartesian point belongs to one and only one lattice translate. -/
theorem cell_partition (x : Point) : ∃! p : Site, fcc p ∧ x - embed p ∈ cell := by
  have hd : LinearMap.det primitive.toLin' ≠ 0 := by
    rw [LinearMap.det_toLin', primitive_det]
    norm_num
  have bij : Function.Bijective primitive.toLin' :=
    (primitive.toLin'.equivOfDetNeZero hd).bijective
  obtain ⟨y,rfl⟩ := bij.2 x
  let u : Site := fun i => ⌊y i⌋
  refine ⟨combine u, ⟨combine_mem u, y - embed u, (box_floor y u).mpr rfl, ?_⟩,?_⟩
  · rw [map_sub, combine_embed]
  · rintro p ⟨hp,v,hv,e⟩
    obtain ⟨w,rfl,_⟩ := (fcc_coordinates p).mp hp
    rw [← combine_embed, ← map_sub] at e
    have he := bij.1 e
    rw [he] at hv
    exact congrArg combine ((box_floor y w).mp hv).symm

theorem cell_volume : volume cell = 2 := by
  rw [cell, Measure.addHaar_image_linearMap, LinearMap.det_toLin', primitive_det,
    unitBox, Real.volume_pi_Ico (a := fun _ : Fin 3 => 0) (b := fun _ => 1)]
  norm_num

/-- The standard 3-ball volume formula divided by the proved cell volume.
The equality of a ball's Lebesgue measure with that formula is an explicit
hypothesis of this arithmetic consequence. -/
theorem fraction_of_ball_volume {V : ℝ}
    (hV : V = 4 * Real.pi * radius^3 / 3) :
    V / volume.real cell = Real.pi / (3 * Real.sqrt 2) := by
  rw [hV, Measure.real, cell_volume, radius]
  have s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have t : (2 : ENNReal).toReal = 2 := by norm_num
  rw [t, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (Real.pi / 2 * (Real.sqrt 2 ^ 2 + 2)) * s

end
end Synergetics.Packing
