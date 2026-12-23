import Synergetics.Coxeter
import Mathlib.Data.Set.Card

/-!
# The 9 and 25 great circles of the cuboctahedron

We use one integer normal for each antipodal pair of directions. The
sphere is the round sphere in the original raw Cartesian coordinates.

A cuboctahedron gives 25 central planes. The nine mirrors sort and
sign the coordinates. They cut the sphere into 48 chambers, as in
[BowdenEtAl2017], pp. 4-5. The other sixteen planes subdivide each
chamber. Only four of their signs can vary once the coordinates
are positive and strictly decreasing.

[Fuller1975], Sections 450.11-16 and 451.01, gives the four families
of axes and the number of vertices on their equators. Compare
`directions_on_circles`. The triangle in Figure 453.01 occupies
one chamber. Here `subdivision` gives seven sign patterns there.
A segment inside the corresponding cone projects to a path on
the sphere. Conversely a connected set cannot change signs off
the circles. Thus `grid_components` counts 336 connected regions.
Their shapes are a separate question. [FearnleyMoberly2004],
p. 342, identifies a quadrilateral amid the triangles.

References
[Fuller1975] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Macmillan, 1975. isbn:0-02-541870-X

[BowdenEtAl2017] Laney Bowden, Andrea Haynes, Clayton Shonkwiler and Aaron Shukert.
Spherical Geometry and the Least Symmetric Triangle.
Preprint, 2017. arxiv:1708.01559

[FearnleyMoberly2004] Chris Fearnley and Jeannie Moberly.
Supercircles: Expanding Buckminster Fuller's Foldable Circle Models.
Bridges Proceedings, pp. 341-342, 2004.
-/

set_option autoImplicit false
namespace Synergetics.Coxeter
open Lattice
noncomputable section

/-- Three coordinate and six diagonal mirror planes. -/
def mirrors : List Site :=
  [![1,0,0],![0,1,0],![0,0,1],![1,-1,0],![1,1,0],
   ![1,0,-1],![1,0,1],![0,1,-1],![0,1,1]]

/-- The extra planes meeting the strict chamber x > y > z > 0. -/
def cuts : List Site := [![1,-1,-1],![1,-2,-1],![1,-2,1],![1,-1,-2]]

/-- The twelve other extra planes avoid the strict chamber. -/
def rest : List Site :=
  [![1,1,1],![1,1,-1],![1,-1,1],![2,1,1],![2,-1,1],![2,1,-1],![2,-1,-1],
   ![1,2,1],![1,2,-1],![1,1,2],![1,1,-2],![1,-1,2]]

/-- Collect the mirrors, the four planes that cut the open chamber and the remaining planes. -/
def grid : List Site := mirrors ++ cuts ++ rest

/-- Evaluate the linear form with integer normal `v`. -/
def value (v : Site) (p : Point) : ℝ := ∑ i, (v i : ℝ) * p i

/-- Intersect the plane through the origin normal to `v` with the sphere. -/
def circle (v : Site) : Set Point := {p | p ∈ sphere ∧ value v p = 0}

/-- Require every listed form to be nonzero at the point. -/
def Off (l : List Site) (p : Point) : Prop := ∀ v ∈ l, value v p ≠ 0

/-- Require identical strict signs for all listed forms at two points. -/
def Same (l : List Site) (p q : Point) : Prop := ∀ v ∈ l, 0 < value v p * value v q

/-- Compute the integer inner product before passing to real coordinates. -/
def normalDot (u v : Site) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- A strict Gram inequality certifies distinct planes independently of
which sign of each normal was used. -/
theorem distinct_normals : mirrors.length = 9 ∧ grid.length = 25 ∧
    (∀ v ∈ grid, 0 < normalDot v v) ∧
    grid.Pairwise (fun u v => normalDot u v ^ 2 < normalDot u u * normalDot v v) := by
  decide +kernel

/-- Count the twelve possible step directions that lie in the plane. -/
def incident (v : Site) : ℕ :=
  (FCC.moves.filter fun p => decide (normalDot v (FCC.site p) = 0)).length

/-- Great-circle incidences with the twelve nearest-neighbor directions. -/
theorem directions_on_circles :
    (grid.filter fun v => incident v == 6).length = 4 ∧
    (grid.filter fun v => incident v == 4).length = 3 ∧
    (grid.filter fun v => incident v == 2).length = 18 := by
  decide +kernel

variable {p q r : Point} {l : List Site}

/-- Moving the point and its normal by the same signed permutation preserves evaluation. -/
private theorem value_act (g : Signed) (v : Site) (x : Point) :
    value (act g v) (act g x) = value v x := by
  unfold value
  rw [← Equiv.sum_comp g.pick (fun i => (v i : ℝ) * x i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [act]
  split <;> simp

/-- Reversing a normal reverses the sign of the form. -/
private theorem value_neg (v : Site) (x : Point) : value (-v) x = -value v x := by
  simp [value,Finset.sum_neg_distrib]

/-- Require each transformed normal or its negative to occur in the list. -/
private def Stable (l : List Site) (g : Signed) : Prop :=
  ∀ v ∈ l, act g v ∈ l ∨ -(act g v) ∈ l

private instance (l : List Site) (g : Signed) : Decidable (Stable l g) := by
  unfold Stable
  infer_instance

/-- Check the mirror list and the full list on the three generators. -/
private theorem stable_base :
    (Stable mirrors s₁ ∧ Stable mirrors s₂ ∧ Stable mirrors s₃) ∧
    (Stable grid s₁ ∧ Stable grid s₂ ∧ Stable grid s₃) := by decide +kernel

/-- Pull two points back through a signed permutation that preserves the planes. -/
private theorem Same.forward (h : Same l p q) (g : Signed) (hs : Stable l g) :
    Same l (act g⁻¹ p) (act g⁻¹ q) := by
  intro v hv
  have eq (x : Point) : value v (act g⁻¹ x) = value (act g v) x := by
    rw [← value_act g, ← act_mul, mul_inv_cancel, act_one]
  rw [eq,eq]
  rcases hs v hv with ht | ht
  · exact h _ ht
  · simpa only [value_neg,neg_mul_neg] using h _ ht

/-- Stability on the generators makes sign agreement invariant under the whole group. -/
private theorem Same.action (base : Stable l s₁ ∧ Stable l s₂ ∧ Stable l s₃)
    (g : Signed) : Same l (act g p) (act g q) ↔ Same l p q := by
  have hg : g ∈ Subgroup.closure ({s₁,s₂,s₃} : Set Signed) := by rw [generators]; trivial
  -- Extend the sign test from generators by closure under multiplication and inversion.
  induction hg using Subgroup.closure_induction generalizing p q with
  | mem u hu =>
    have hs : Stable l u := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl|rfl|rfl
      · exact base.1
      · exact base.2.1
      · exact base.2.2
    have hi : u⁻¹ = u := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl|rfl|rfl <;> decide
    constructor
    · intro h
      simpa only [act_inv] using h.forward u hs
    · intro h
      rw [← hi]
      exact h.forward _ hs
  | one => rfl
  | mul x y _ _ a b =>
    rw [act_mul,act_mul]
    exact Iff.trans a b
  | inv x _ a =>
    have t := a (p := act x⁻¹ p) (q := act x⁻¹ q)
    rw [← act_mul, ← act_mul, mul_inv_cancel, act_one, act_one] at t
    exact t.symm

/-- Signed permutations carry mirror chambers to mirror chambers. -/
theorem mirrors_act (g : Signed) : Same mirrors (act g p) (act g q) ↔ Same mirrors p q :=
  Same.action stable_base.1 g

/-- Signed permutations preserve agreement of all 25 signs. -/
theorem grid_act (g : Signed) : Same grid (act g p) (act g q) ↔ Same grid p q :=
  Same.action stable_base.2 g


/-- Sign agreement is symmetric. -/
theorem Same.symm (h : Same l p q) : Same l q p := by
  intro v hv
  rw [mul_comm]
  exact h v hv

/-- Use the common nonzero signs at the middle point to compare the endpoints. -/
theorem Same.trans (a : Same l p q) (b : Same l q r) : Same l p r := by
  intro v hv
  have c := mul_pos_iff.mp (a v hv)
  have d := mul_pos_iff.mp (b v hv)
  apply mul_pos_iff.mpr
  rcases c with ⟨c₁,c₂⟩|⟨c₁,c₂⟩ <;> rcases d with ⟨d₁,d₂⟩|⟨d₁,d₂⟩
  · exact Or.inl ⟨c₁,d₂⟩
  · exact False.elim (lt_asymm c₂ d₁)
  · exact False.elim (lt_asymm c₂ d₁)
  · exact Or.inr ⟨c₁,d₂⟩

/-- A point agrees with itself exactly when it avoids every listed plane. -/
theorem same_self : Same l p p ↔ Off l p := by
  simp only [Same,Off,mul_self_pos]

/-- Agreement forces the first point off every plane. -/
theorem Same.off (h : Same l p q) : Off l p := same_self.mp (h.trans h.symm)

/-- Split sign agreement over a concatenated list. -/
private theorem same_append (a b : List Site) :
    Same (a ++ b) p q ↔ Same a p q ∧ Same b p q := by
  simp only [Same,List.mem_append,or_imp,forall_and]

/-- Separate the mirrors, the four cuts and the other forms. -/
theorem grid_split : Same grid p q ↔ (Same mirrors p q ∧ Same cuts p q) ∧ Same rest p q := by
  rw [grid,same_append,same_append]

/-- Describe the open chamber by three strict coordinate inequalities. -/
private theorem strict_coords : Strict p ↔ p 1 < p 0 ∧ p 2 < p 1 ∧ 0 < p 2 := by
  constructor
  · intro h
    exact ⟨h.1 (by decide : (0 : Fin 3) < 1),h.1 (by decide : (1 : Fin 3) < 2),h.2 2⟩
  · rintro ⟨a,b,c⟩
    constructor
    · apply Fin.strictAnti_iff_succ_lt.mpr
      intro i
      fin_cases i
      · exact a
      · exact b
    · intro i
      fin_cases i
      · exact c.trans (b.trans a)
      · exact c.trans b
      · exact c

/-- All chosen mirror forms are positive in the open chamber. -/
private theorem strict_mirrors (h : Strict p) : ∀ v ∈ mirrors, 0 < value v p := by
  obtain ⟨a,b,c⟩ := strict_coords.mp h
  norm_num [mirrors, value, Fin.sum_univ_three,Matrix.cons_val_two]
  all_goals repeat' first | constructor | linarith

/-- The remaining twelve forms have fixed positive signs there too. -/
private theorem strict_rest (h : Strict p) : ∀ v ∈ rest, 0 < value v p := by
  obtain ⟨a,b,c⟩ := strict_coords.mp h
  norm_num [rest, value, Fin.sum_univ_three,Matrix.cons_val_two]
  all_goals repeat' first | constructor | linarith

/-- Avoiding the mirrors rules out zero coordinates and ties in absolute value. -/
theorem regular_of_off (h : Off mirrors p) : Regular p := by
  norm_num [Off,mirrors,value,Fin.sum_univ_three,Matrix.cons_val_two] at h
  -- The three axis forms forbid zeros. The sum and difference forms forbid ties.
  rcases h with ⟨a,b,c,d,e,f,g,u,v⟩
  constructor
  · intro i j hij
    by_contra ne
    have pair (x y : ℝ) (h : x + -y ≠ 0) (k : x + y ≠ 0) : |x| ≠ |y| := by
      intro he
      rcases abs_eq_abs.mp he with l|l
      · exact h (by linarith)
      · exact k (by linarith)
    have x := pair _ _ d e
    have y := pair _ _ f g
    have z := pair _ _ u v
    fin_cases i <;> fin_cases j <;>
      first | exact ne rfl | exact x hij | exact x hij.symm | exact y hij | exact y hij.symm |
        exact z hij | exact z hij.symm
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact c

/-- Matching the mirror signs of an interior point characterizes the open chamber. -/
theorem chamber_mirrors (h : Strict p) : Same mirrors p q ↔ Strict q := by
  constructor
  · intro same
    have hp : ∀ v ∈ mirrors, 0 < value v q := by
      intro v hv
      rcases mul_pos_iff.mp (same v hv) with e|e
      · exact e.2
      · exact False.elim (lt_asymm (strict_mirrors h v hv) e.1)
    norm_num [mirrors,value,Fin.sum_univ_three,Matrix.cons_val_two] at hp
    rcases hp with ⟨a,b,c,d,e,f,g,u,v⟩
    exact strict_coords.mpr ⟨by linarith,by linarith,c⟩
  · exact fun hq v hv => mul_pos (strict_mirrors h v hv) (strict_mirrors hq v hv)

/-- Inside this chamber only the four cut signs need comparison. -/
theorem chamber_grid (h : Strict p) : Same grid p q ↔ Strict q ∧ Same cuts p q := by
  rw [grid_split,chamber_mirrors h]
  exact ⟨And.left,fun a => ⟨a,fun v hv => mul_pos (strict_rest h v hv) (strict_rest a.1 v hv)⟩⟩

/-- Witness rays for the seven sectors inside the open chamber. -/
def rays : Fin 7 → Site := fun i =>
  match i.val with
  | 0 => ![5,4,2]
  | 1 => ![6,2,1]
  | 2 => ![6,3,1]
  | 3 => ![6,3,2]
  | 4 => ![6,4,3]
  | 5 => ![8,5,1]
  | _ => ![9,6,2]

/-- The form at a lattice point is the real image of the integer inner product. -/
theorem value_embed (u v : Site) : value u (embed v) = (normalDot u v : ℝ) := by
  simp [value,embed,Fin.sum_univ_three,normalDot]

/-- All seven sample rays lie in the open chamber. -/
theorem rays_strict (i : Fin 7) : Strict (embed (rays i)) := by
  rw [strict_coords]
  fin_cases i <;> norm_num [embed,rays,Matrix.cons_val_two]

/-- Two sample rays match on all cuts exactly when their indices agree. -/
private theorem rays_separate (i j : Fin 7) :
    Same cuts (embed (rays i)) (embed (rays j)) ↔ i = j := by
  have h : ∀ a b : Fin 7, (∀ v ∈ cuts, 0 < normalDot v (rays a) * normalDot v (rays b)) ↔
      a = b := by decide +kernel
  simp only [Same,value_embed,← Int.cast_mul, Int.cast_pos]
  exact h i j

set_option maxHeartbeats 1400000 in
/-- Each point of the open chamber off the cuts matches one of the seven samples. -/
private theorem ray_exists (hp : Strict p) (h : Off cuts p) :
    ∃ i, Same cuts p (embed (rays i)) := by
  obtain ⟨a,b,c⟩ := strict_coords.mp hp
  norm_num [Off,cuts,value,Fin.sum_univ_three,Matrix.cons_val_two] at h
  obtain ⟨f,g,k,u⟩ := h
  -- Split on the signs of the cuts and use the coordinate order to rule out impossible combinations.
  rcases lt_or_gt_of_ne g with g' | g'
  · rcases lt_or_gt_of_ne f with f' | f'
    · rcases lt_or_gt_of_ne k with k' | k'
      · refine ⟨0,?_⟩
        norm_num [Same,cuts,value,Fin.sum_univ_three,Matrix.cons_val_two,embed,rays]
        all_goals repeat' first | constructor | linarith
      · refine ⟨4,?_⟩
        norm_num [Same,cuts,value,Fin.sum_univ_three,Matrix.cons_val_two,embed,rays]
        all_goals repeat' first | constructor | linarith
    · rcases lt_or_gt_of_ne k with k' | k'
      · rcases lt_or_gt_of_ne u with u' | u'
        · refine ⟨6,?_⟩
          norm_num [Same,cuts,value,Fin.sum_univ_three,Matrix.cons_val_two,embed,rays]
          all_goals repeat' first | constructor | linarith
        · refine ⟨5,?_⟩
          norm_num [Same,cuts,value,Fin.sum_univ_three,Matrix.cons_val_two,embed,rays]
          all_goals repeat' first | constructor | linarith
      · rcases lt_or_gt_of_ne u with u' | u'
        · refine ⟨3,?_⟩
          norm_num [Same,cuts,value,Fin.sum_univ_three,Matrix.cons_val_two,embed,rays]
          all_goals repeat' first | constructor | linarith
        · refine ⟨2,?_⟩
          norm_num [Same,cuts,value,Fin.sum_univ_three,Matrix.cons_val_two,embed,rays]
          all_goals repeat' first | constructor | linarith
  · refine ⟨1,?_⟩
    norm_num [Same,cuts,value,Fin.sum_univ_three,Matrix.cons_val_two,embed,rays]
    all_goals repeat' first | constructor | linarith


/-- Each point in the open chamber off the grid matches a unique sample on all planes. -/
theorem subdivision (hp : Strict p) (h : Off grid p) :
    ∃! i, Same grid p (embed (rays i)) := by
  obtain ⟨i,hi⟩ := ray_exists hp (same_self.mp (grid_split.mp (same_self.mpr h)).1.2)
  refine ⟨i, (chamber_grid hp).mpr ⟨rays_strict i,hi⟩, ?_⟩
  intro j hj
  exact (rays_separate j i).mp (((chamber_grid hp).mp hj).2.symm.trans hi)


/-- Scalar multiplication of the point scales the form by the same factor. -/
theorem value_scale (v : Site) (p : Point) (a : ℝ) :
    value v (a • p) = a * value v p := by
  simp only [value,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
  ring

/-- Normalize a vector by the square root of its squared length. -/
def radial (p : Point) : Point := (Real.sqrt (norm2 p))⁻¹ • p

/-- A vector of positive squared length normalizes to the sphere. -/
theorem radial_mem {p : Point} (h : 0 < norm2 p) : radial p ∈ sphere := by
  have eq (a : ℝ) : norm2 (a • p) = a^2 * norm2 p := by
    simp only [norm2, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    ring
  change norm2 (radial p) = 1
  rw [radial,eq,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

/-- Positive radial normalization of the second point preserves sign agreement. -/
theorem Same.radial_right (h : Same l p q) (hq : 0 < norm2 q) : Same l p (radial q) := by
  intro v hv
  rw [radial,value_scale,mul_left_comm]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq)) (h v hv)

/-- A regular point has positive squared length. -/
theorem positive_norm (h : Regular p) : 0 < norm2 p := by
  rw [norm2, Fin.sum_univ_three]
  exact add_pos (add_pos (sq_pos_of_ne_zero (h.2 0)) (sq_pos_of_ne_zero (h.2 1)))
    (sq_pos_of_ne_zero (h.2 2))

/-- Open spherical sector specified by the signs of all linear forms. -/
def sector (l : List Site) (p : Point) : Set Point := {q | q ∈ sphere ∧ Same l p q}

/-- Collect the distinct spherical sign classes of points off the listed planes. -/
def sectors (l : List Site) : Set (Set Point) :=
  {s | ∃ p ∈ sphere, Off l p ∧ sector l p = s}

/-- Points with matching signs define the same spherical sector. -/
theorem Same.sector_eq (h : Same l p q) : sector l p = sector l q := by
  ext x
  exact ⟨fun u => ⟨u.1,h.symm.trans u.2⟩,fun u => ⟨u.1,h.trans u.2⟩⟩

/-- Count sectors from the unique chamber and sample index for each point off the planes. -/
private theorem sector_count {n : ℕ} (sample : Fin n → Point)
    (ha : ∀ g p q, Same l (act g p) (act g q) ↔ Same l p q)
    (hm : ∀ p q, Same l p q → Same mirrors p q)
    (hb : ∀ i, Strict (sample i) ∧ Off l (sample i))
    (hc : ∀ p, Strict p → Off l p → ∃! i, Same l p (sample i)) :
    (sectors l).ncard = 48*n := by
  -- Use the inverse signed permutation to carry a sample out of the standard chamber.
  let rep := fun z : Signed × Fin n => act z.1⁻¹ (sample z.2)
  have evaluate (z : Signed × Fin n) (x : Point) :
      Same l x (rep z) ↔ Same l (act z.1 x) (sample z.2) := by
    rw [← ha z.1 x (rep z)]
    unfold rep
    rw [← act_mul, mul_inv_cancel, act_one]
  have valid (z : Signed × Fin n) : Off l (rep z) := by
    rw [← same_self]
    exact (ha _ _ _).mpr (same_self.mpr (hb z.2).2)
  have reg (x : Point) (h : Off l x) : Regular x :=
    regular_of_off (same_self.mp (hm _ _ (same_self.mpr h)))
  -- The chamber is unique first. Within it the sample index is unique.
  have repr (x : Point) (h : Off l x) : ∃! z, Same l x (rep z) := by
    obtain ⟨g,hg,ug⟩ := unique_sector (reg x h)
    have hg' := same_self.mp ((ha g _ _).mpr (same_self.mpr h))
    obtain ⟨i,hi,ui⟩ := hc _ hg hg'
    refine ⟨(g,i), (evaluate _ _).mpr hi, ?_⟩
    rintro ⟨f,j⟩ hf
    have t : Same l (act f x) (sample j) := (evaluate _ _).mp hf
    have eg : f = g := ug f ((chamber_mirrors (hb j).1).mp (hm _ _ t.symm))
    subst f
    exact Prod.ext rfl (ui _ t)
  let images := fun z => sector l (rep z)
  have eq : sectors l = images '' Set.univ := by
    ext s
    constructor
    · rintro ⟨x,_,hx,rfl⟩
      obtain ⟨z,hz,_⟩ := repr x hx
      exact ⟨z,Set.mem_univ _,hz.sector_eq.symm⟩
    · rintro ⟨z,_,rfl⟩
      have h := valid z
      have e := positive_norm (reg _ h)
      exact ⟨radial (rep z),radial_mem e,((same_self.mpr h).radial_right e).symm.off,
        ((same_self.mpr h).radial_right e).sector_eq.symm⟩
  -- Equality of two sectors forces their representatives to have the same label.
  have inj : Function.Injective images := by
    intro z w e
    have h := valid z
    have t := positive_norm (reg _ h)
    have y : radial (rep z) ∈ images z := ⟨radial_mem t,(same_self.mpr h).radial_right t⟩
    rw [e] at y
    have hy := (same_self.mpr h).radial_right t
    exact (repr _ h).unique (same_self.mpr h) (hy.trans y.2.symm)
  rw [eq, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, signed_card, Fintype.card_fin]

/-- With no interior cuts, one sample in each of the 48 chambers suffices. -/
theorem mirror_count : (sectors mirrors).ncard = 48 := by
  have s := rays_strict 0
  have h := sector_count (l := mirrors) (n := 1) (fun _ => embed (rays 0))
    (fun g _ _ => mirrors_act g) (fun _ _ a => a)
    (fun _ => ⟨s,same_self.mp ((chamber_mirrors s).mpr s)⟩)
    (fun _ a _ => ⟨0,(chamber_mirrors a).mpr s,fun _ _ => Subsingleton.elim _ _⟩)
  exact h

/-- The seven samples in each chamber give 336 spherical sign classes. -/
theorem grid_count : (sectors grid).ncard = 336 := by
  have h := sector_count (l := grid) (n := 7) (fun i => embed (rays i))
    (fun g _ _ => grid_act g) (fun _ _ a => (grid_split.mp a).1.1)
    (fun i => ⟨rays_strict i,same_self.mp ((chamber_grid (rays_strict i)).mpr
      ⟨rays_strict i,(rays_separate i i).mpr rfl⟩)⟩)
    (fun _ a b => subdivision a b)
  exact h

/-- Removing the union of the listed circles from the round sphere. -/
def complementOf (l : List Site) : Set Point := {p | p ∈ sphere ∧ Off l p}

/-- Remove the spherical zero sets of the listed forms.
Each nonzero normal gives a great circle. -/
theorem complementOf_eq (l : List Site) :
    complementOf l = sphere \ {p | ∃ v ∈ l, p ∈ circle v} := by
  ext x
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    rintro ⟨v,h,_,e⟩
    exact b v h e
  · rintro ⟨a,b⟩
    exact ⟨a,fun v h e => b ⟨v,h,a,e⟩⟩

/-- Each form is continuous as a finite sum of coordinate functions times constants. -/
private theorem continuous_value (v : Site) : Continuous (value v) := by
  simp only [value, Fin.sum_univ_three, show value v =
    fun p => (v 0:ℝ)*p 0 + (v 1:ℝ)*p 1 + (v 2:ℝ)*p 2 from by
      funext p; rw [value,Fin.sum_univ_three]]
  fun_prop

/-- A fixed strict sign pattern cuts out a convex intersection of open half-spaces. -/
private theorem cone_convex (l : List Site) (p : Point) :
    Convex ℝ {x | Same l p x} := by
  intro x hx y hy a b ha hb eq v hv
  have h₁ := hx v hv
  have h₂ := hy v hv
  have e : value v p * value v (a • x + b • y) =
      a * (value v p * value v x) + b * (value v p * value v y) := by
    simp only [value,Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,smul_eq_mul]
    ring
  rw [e]
  rcases eq_or_lt_of_le ha with t|t
  · have e' : b = 1 := by linarith
    rw [← t,e',zero_mul,zero_add,one_mul]
    exact h₂
  · exact add_pos_of_pos_of_nonneg (mul_pos t h₁) (mul_nonneg hb h₂.le)

/-- Squared length is a continuous function of the coordinates. -/
private theorem norm2_cont : Continuous norm2 := by
  have h : norm2 = fun p => p 0 ^2 + p 1 ^2 + p 2 ^2 := by funext p; rw [norm2,Fin.sum_univ_three]
  rw [h]
  fun_prop

/-- When avoiding the planes implies regularity, radial projection gives paths in each sector. -/
theorem sector_path_connected (reg : ∀ x, Off l x → Regular x)
    (h : Off l p) : IsPathConnected (sector l p) := by
  -- Project the convex cone radially. Regularity keeps the normalization away from zero.
  let C := {x | Same l p x}
  have pos (x) (hx : x ∈ C) : 0 < norm2 x := positive_norm (reg x (Same.symm hx).off)
  have cont : ContinuousOn radial C :=
    (norm2_cont.sqrt.continuousOn.inv₀ (fun x hx => (Real.sqrt_pos.mpr (pos x hx)).ne')).smul
      continuousOn_id
  have pc : IsPathConnected C := (cone_convex l p).isPathConnected ⟨p,same_self.mpr h⟩
  have image : sector l p = radial '' C := by
    ext x
    constructor
    · rintro ⟨hx,hs⟩
      refine ⟨x,hs,?_⟩
      change norm2 x = 1 at hx
      rw [radial,hx,Real.sqrt_one,inv_one,one_smul]
    · rintro ⟨y,hy,rfl⟩
      exact ⟨radial_mem (pos _ hy), Same.radial_right hy (pos _ hy)⟩
  rw [image]
  exact pc.image' cont

/-- A listed form cannot change sign on a preconnected subset of the complement. -/
theorem same_of_preconnected {s : Set Point} (hs : s ⊆ complementOf l)
    (hc : IsPreconnected s) (hp : p ∈ s) (hq : q ∈ s) : Same l p q := by
  intro v hv
  have hne : (0:ℝ) ∉ value v '' s := by
    rintro ⟨x,hx,e⟩
    exact (hs hx).2 v hv e
  -- A sign change would force zero into the connected image of the set.
  have t := (continuous_value v).continuousOn (s := s)
  rcases lt_or_gt_of_ne ((hs hp).2 v hv) with a|a <;>
    rcases lt_or_gt_of_ne ((hs hq).2 v hv) with b|b
  · exact mul_pos_of_neg_of_neg a b
  · exact False.elim (hne (hc.intermediate_value hp hq t ⟨a.le,b.le⟩))
  · exact False.elim (hne (hc.intermediate_value hq hp t ⟨b.le,a.le⟩))
  · exact mul_pos a b

/-- Under the regularity assumption, a sector is a whole connected component. -/
theorem sector_component (reg : ∀ x, Off l x → Regular x)
    (h : p ∈ complementOf l) :
    sector l p = connectedComponentIn (complementOf l) p := by
  apply Set.Subset.antisymm
  · have pc := (sector_path_connected reg h.2).isConnected.isPreconnected
    exact pc.subset_connectedComponentIn ⟨h.1,same_self.mpr h.2⟩
      (fun _ hx => ⟨hx.1,hx.2.symm.off⟩)
  · intro q hq
    have sub := connectedComponentIn_subset (complementOf l) p
    exact ⟨(sub hq).1, same_of_preconnected sub isPreconnected_connectedComponentIn
      (mem_connectedComponentIn h) hq⟩

/-- Collect the connected components of the spherical complement. -/
def regions (l : List Site) : Set (Set Point) :=
  {s | ∃ p ∈ complementOf l, connectedComponentIn (complementOf l) p = s}

/-- If the complement avoids singular directions, its components are the sign sectors. -/
theorem regions_eq (reg : ∀ x, Off l x → Regular x) : regions l = sectors l := by
  ext s
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨p,h.1,h.2,sector_component reg h⟩
  · rintro ⟨p,a,b,rfl⟩
    exact ⟨p,⟨a,b⟩,(sector_component reg ⟨a,b⟩).symm⟩

/-- The nine mirror circles leave 48 connected regions on the sphere. -/
theorem mirror_components : (regions mirrors).ncard = 48 := by
  rw [regions_eq (l := mirrors) (fun _ h => regular_of_off h),mirror_count]

/-- The 25 circles leave 336 connected regions on the sphere. -/
theorem grid_components : (regions grid).ncard = 336 := by
  have reg : ∀ x, Off grid x → Regular x := by
    intro x h
    exact regular_of_off (same_self.mp (grid_split.mp (same_self.mpr h)).1.1)
  rw [regions_eq reg,grid_count]

/-- Any nonzero evaluation rules out the zero vector. -/
private theorem norm_positive_of_value {v : Site} (h : value v p ≠ 0) : 0 < norm2 p := by
  rw [norm2,Fin.sum_univ_three]
  by_contra! hn
  have ha := sq_nonneg (p 0)
  have hb := sq_nonneg (p 1)
  have hc := sq_nonneg (p 2)
  have a : p 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have b : p 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have c : p 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  exact h (by simp [value,Fin.sum_univ_three,a,b,c])

/-- The projection of the second normal onto the first plane gives a
witness on exactly one circle after radial normalization. -/
theorem distinct_circles {u v : Site}
    (h : normalDot u v ^ 2 < normalDot u u * normalDot v v) : circle u ≠ circle v := by
  -- Subtract the component along the first normal, clearing the denominator to keep integer
  -- coordinates.
  let w : Site := normalDot u u • v - normalDot u v • u
  have hu : normalDot u w = 0 := by
    simp only [w, normalDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hv : normalDot v w = normalDot u u * normalDot v v - normalDot u v ^ 2 := by
    simp only [w, normalDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpos : 0 < normalDot v w := by rw [hv]; exact sub_pos.mpr h
  have hm : 0 < value v (embed w) := by rw [value_embed]; exact Int.cast_pos.mpr hpos
  have hq := norm_positive_of_value hm.ne'
  have mem : radial (embed w) ∈ circle u := by
    refine ⟨radial_mem hq, ?_⟩
    rw [radial,value_scale,value_embed,hu,Int.cast_zero,mul_zero]
  intro e
  rw [e] at mem
  have z := mem.2
  rw [radial,value_scale] at z
  exact (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq)) hm).ne' z

/-- Distinct normals in the grid define distinct circle sets with no repetition. -/
theorem grid_nodup : (grid.map circle).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact distinct_normals.2.2.2.imp (fun h => distinct_circles h)

/-- The mirror sublist also defines distinct circle sets. -/
theorem mirrors_nodup : (mirrors.map circle).Nodup := by
  have h := grid_nodup
  rw [grid,List.map_append,List.map_append] at h
  exact h.of_append_left.of_append_left

end
end Synergetics.Coxeter
