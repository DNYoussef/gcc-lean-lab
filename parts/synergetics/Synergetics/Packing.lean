import Synergetics.Distance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# FCC as a Euclidean sphere packing

Raw Cartesian lattice spacing is used throughout. The previous distance
normalization divides squared lengths by two. The open balls have radius
√2/2. The contact count is local to the exhibited packing.

Take the even-sum lattice of [TorquatoJiao2013], p. 13, equation
(46), in dimension three. The nonzero squared lengths are positive
even integers. The shortest displacements change two coordinates by
one. Their twelve choices give `fcc_contacts` at each occupied site.

The columns of `primitive` generate the whole lattice. Taking floors
in those coordinates gives a unique cell even on a boundary. The
linear image formula of [Mathlib2026] gives volume two for that cell.

For the lattice fraction compare [MarcotteTorquato2013], p. 5,
equation (3). In `fraction_of_ball_volume` the supplied real number V satisfies the
ball volume formula. The theorem divides V by the cell volume. Identifying V with
the measure of an actual ball is a separate step.
A proof about the limiting density or the best possible packing
would need further arguments.

References
[TorquatoJiao2013] Salvatore Torquato and Yang Jiao.
Effect of Dimensionality on the Percolation Thresholds of Various d-Dimensional Lattices.
Author preprint, version 1, 2013. arxiv:1302.0332

[MarcotteTorquato2013] Etienne Marcotte and Salvatore Torquato.
An Efficient Linear Programming Algorithm to Generate the Densest Lattice Sphere Packings.
Author preprint, version 2, 2013. arxiv:1304.5003

[Mathlib2026] The mathlib community.
Mathlib.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.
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

/-- Each summand in the integer squared norm is nonnegative. -/
theorem sqNorm_nonneg {n : ℕ} (p : Fin n → ℤ) : 0 ≤ sqNorm p :=
  Finset.sum_nonneg fun i _ => sq_nonneg (p i)

/-- A single squared coordinate is bounded by the sum of all of them. -/
theorem coordinate_le {n : ℕ} (p : Fin n → ℤ) (i : Fin n) : (p i)^2 ≤ sqNorm p :=
  Finset.single_le_sum (f := fun j => (p j)^2)
    (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)

/-- Euclidean distance between centers is the square root of the integer squared displacement. -/
theorem center_dist {n : ℕ} (p q : Fin n → ℤ) :
    -- Compare the coordinate formula for Euclidean distance with the cast integer sum.
    dist (center p) (center q) = Real.sqrt (sqNorm (q-p) : ℝ) := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  congr 1
  simp only [sqNorm, Int.cast_sum, Int.cast_pow, Pi.sub_apply, Int.cast_sub, Real.dist_eq, sq_abs]
  rfl

/-- Every nonzero integer vector of even coordinate sum has squared norm
at least two. The parity of an integer and its square is the same. -/
theorem even_sum_minimum {n : ℕ} (p : Fin n → ℤ)
    (hs : 2 ∣ ∑ i, p i) (hne : p ≠ 0) : 2 ≤ sqNorm p := by
  -- Each square differs from its coordinate by a product of consecutive integers.
  have h : 2 ∣ ∑ i, ((p i)^2 - p i) := by
    apply Finset.dvd_sum
    intro i _
    rw [show (p i)^2-p i = (p i-1)*((p i-1)+1) by ring]
    exact even_iff_two_dvd.mp (Int.even_mul_succ_self _)
  rw [Finset.sum_sub_distrib] at h
  -- A nonzero coordinate forces the even squared norm to be strictly positive.
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change p i ≠ 0 at hi
  have pos := sq_pos_of_ne_zero hi
  have le := coordinate_le p i
  unfold sqNorm at *
  omega

/-- Distinct even-sum sites are at least the square root of two apart. -/
theorem fcc_minimum {p q : Site} (hp : fcc p) (hq : fcc q) (hne : p ≠ q) :
    Real.sqrt 2 ≤ dist (center p) (center q) := by
  -- Apply the parity bound to the difference of the two occupied sites.
  have hs := fcc_sub hq hp
  have h := even_sum_minimum (q-p) (by rw [Fin.sum_univ_three]; exact hs)
    (sub_ne_zero.mpr (Ne.symm hne))
  rw [center_dist]
  exact Real.sqrt_le_sqrt (by exact_mod_cast h)

/-- Half the least possible center separation in the raw coordinates. -/
def radius : ℝ := Real.sqrt 2 / 2

/-- The open balls have positive radius. -/
theorem radius_pos : 0 < radius := by
  unfold radius
  positivity

/-- Open balls at distinct lattice sites have disjoint interiors and share no points. -/
theorem fcc_packing {p q : Site} (hp : fcc p) (hq : fcc q) (hne : p ≠ q) :
    Disjoint (Metric.ball (center p) radius) (Metric.ball (center q) radius) := by
  -- The two radii add to the minimum separation.
  apply Metric.ball_disjoint_ball
  rw [radius, add_halves]
  exact fcc_minimum hp hq hne

/-- Contact at twice the chosen radius is exactly a first-shell displacement. -/
theorem fcc_contact_iff (p q : Site) :
    dist (center p) (center q) = 2*radius ↔ q-p ∈ shell 1 := by
  -- Remove the square roots before using the integer description of the first shell.
  rw [center_dist, radius, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sqrt_inj (by exact_mod_cast sqNorm_nonneg (q-p)) (by norm_num),
    first_shell, sqNorm, Fin.sum_univ_three]
  norm_cast

/-- The same distance test says that the normalized squared edge length is one. -/
theorem fcc_contact_normalized (p q : Site) :
    dist (center p) (center q) = 2*radius ↔ edgeSq (embed p) (embed q) = 1 :=
  (fcc_contact_iff p q).trans (neighbor_iff p q)

/-- Count all contacts at every occupied site by translating the first shell. -/
theorem fcc_contacts {p : Site} (hp : fcc p) :
    {q : Site | fcc q ∧ dist (center p) (center q) = 2*radius}.ncard = 12 := by
  -- Translate the twelve directions from the origin to the chosen site.
  have h : {q : Site | fcc q ∧ dist (center p) (center q) = 2*radius} =
      (fun z => z + p) '' shell 1 := by
    ext q
    rw [mem_setOf_eq, fcc_contact_iff]
    constructor
    · exact fun hq => ⟨q-p,hq.2,sub_add_cancel _ _⟩
    rintro ⟨z,hz,rfl⟩
    -- The even-sum condition survives addition, so every translated direction reaches a site.
    have hf := hz.1
    refine ⟨?_, by simpa using hz⟩
    simp only [fcc, Pi.add_apply] at hp hf ⊢
    omega
  -- Translation is injective and preserves the shell count.
  rw [h, ncard_image_of_injective _ (fun _ _ he => add_right_cancel he),
    shell_count (by decide : 0 < 1)]
  decide

/-- The three primitive columns are (0,1,1), (1,0,1) and (1,1,0). -/
def primitive : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,1; 1,0,1; 1,1,0]

/-- Express an integer combination of the three primitive columns by pairwise sums. -/
def combine (u : Site) : Site := ![u 1+u 2, u 0+u 2, u 0+u 1]

/-- The determinant of the displayed generator matrix is two. -/
theorem primitive_det : primitive.det = 2 := by
  norm_num [primitive, Matrix.det_fin_three, Matrix.cons_val_two]

/-- Each coefficient occurs twice in the coordinate sum, so the result is an occupied site. -/
theorem combine_mem (u : Site) : fcc (combine u) := by
  change 2 ∣ (u 1 + u 2) + (u 0 + u 2) + (u 0 + u 1)
  omega

/-- The real linear map agrees with integer combinations on embedded coefficients. -/
theorem combine_embed (u : Site) : primitive.toLin' (embed u) = embed (combine u) := by
  rw [Matrix.toLin'_apply]
  -- Check one row of the generator matrix for each output coordinate.
  ext i
  fin_cases i <;>
    simp [primitive, Matrix.mulVec, dotProduct, Fin.sum_univ_three, embed, combine,
      Matrix.cons_val_two]

/-- The occupied sites are exactly the points with a unique integer coefficient triple. -/
theorem fcc_coordinates (p : Site) : fcc p ↔ ∃! u, combine u = p := by
  constructor
  · intro hp
    unfold fcc at hp
    -- Half the coordinate sum is the sum of the three coefficients.
    let s := (p 0 + p 1 + p 2) / 2
    refine ⟨fun i => s - p i, ?_, ?_⟩
    · apply site_ext
      all_goals simp [combine, Matrix.cons_val_two, s]; omega
    -- The three pairwise sums force each coefficient to equal that half-sum minus the corresponding
    -- coordinate.
    · intro u h
      have x : u 1 + u 2 = p 0 := congrFun h 0
      have y : u 0 + u 2 = p 1 := congrFun h 1
      have z : u 0 + u 1 = p 2 := congrFun h 2
      unfold s
      apply site_ext <;> omega
  · rintro ⟨u,rfl,_⟩
    exact combine_mem u

/-- The half-open unit cube of coefficients. Its linear image is `cell`.
The partition proof includes uniqueness at boundary points. -/
def unitBox : Set Point := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1
/-- Map the half-open unit cube by the three primitive columns. -/
def cell : Set Point := primitive.toLin' '' unitBox

/-- The integer shift into the half-open cube is the coordinatewise floor. -/
private theorem box_floor (x : Point) (u : Site) :
    x - embed u ∈ unitBox ↔ (fun i => ⌊x i⌋) = u := by
  -- The half-open interval includes the lower face and omits the upper face, fixing the floor
  -- uniquely.
  simp only [unitBox, Set.mem_pi, Set.mem_univ, forall_const, Pi.sub_apply, embed,
    ← Int.floor_eq_zero_iff, Int.floor_sub_intCast, sub_eq_zero]
  exact funext_iff.symm

/-- Every Cartesian point belongs to one and only one lattice translate. -/
theorem cell_partition (x : Point) : ∃! p : Site, fcc p ∧ x - embed p ∈ cell := by
  -- The determinant lets us pull any Cartesian point back into coefficient coordinates.
  have hd : LinearMap.det primitive.toLin' ≠ 0 := by
    rw [LinearMap.det_toLin', primitive_det]
    norm_num
  have bij : Function.Bijective primitive.toLin' :=
    (primitive.toLin'.equivOfDetNeZero hd).bijective
  obtain ⟨y,rfl⟩ := bij.2 x
  -- The floors of those coordinates supply a lattice translate containing the point.
  let u : Site := fun i => ⌊y i⌋
  refine ⟨combine u, ⟨combine_mem u, y - embed u, (box_floor y u).mpr rfl, ?_⟩,?_⟩
  · rw [map_sub, combine_embed]
  -- Pull a competing translate back by the same injective map to recover the identical floors.
  · rintro p ⟨hp,v,hv,e⟩
    obtain ⟨w,rfl,_⟩ := (fcc_coordinates p).mp hp
    rw [← combine_embed, ← map_sub] at e
    have he := bij.1 e
    rw [he] at hv
    exact congrArg combine ((box_floor y w).mp hv).symm

/-- The generator determinant multiplies unit cube volume by two. -/
theorem cell_volume : volume cell = 2 := by
  -- The half-open cube contributes volume one to the image formula.
  rw [cell, Measure.addHaar_image_linearMap, LinearMap.det_toLin', primitive_det,
    unitBox, Real.volume_pi_Ico (a := fun _ : Fin 3 => 0) (b := fun _ => 1)]
  norm_num

/-- Divide a real number V by the proved cell volume. The hypothesis supplies
the usual ball volume formula for V. Applying the result to the Lebesgue measure
of a ball requires a separate proof of that formula for the ball. -/
theorem fraction_of_ball_volume {V : ℝ}
    (hV : V = 4 * Real.pi * radius^3 / 3) :
    V / volume.real cell = Real.pi / (3 * Real.sqrt 2) := by
  -- Substitute the given value of V and the proved cell volume.
  rw [hV, Measure.real, cell_volume, radius]
  have s : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have t : (2 : ENNReal).toReal = 2 := by norm_num
  -- Clear positive denominators and reduce using the square of the square root of two.
  rw [t, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (Real.pi / 2 * (Real.sqrt 2 ^ 2 + 2)) * s

end
end Synergetics.Packing
