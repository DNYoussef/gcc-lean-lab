import Synergetics.CoxeterCircles
import Mathlib.Data.Finset.Prod

/-!
# The fifteen mirror planes of H₃

Inside each signed octant use positive coordinates x,y,z. The four
projective sign choices for (φ+1,φ,1) give one strictly positive form
and three dominance tests. Repeat cyclically. Thus the sign classes
record the three coordinate signs and the three resulting states.

Which circles give the 120 regions? Take the three coordinate
planes and twelve planes with golden-ratio coefficients. Opposite
roots of [Dechant2012], Proposition 8.1, define the same plane.
After rescaling, their normals give the forms used here.
[CuntzEtAl2022], Section 4.1, identifies this arrangement as
H3 with 15 planes and 120 regions. Compare [FullerIcosahedron1997],
Section 901.02 and Figure 901.03. The full 31-circle drawing
contains two more families of circles.

Here `necessary` and `sufficient` give exactly fifteen possible
patterns in the positive octant. All eight octants have the
same list. Each pattern cuts out a convex cone whose projection
to the sphere is path connected. The theorem `regions_count`
identifies the resulting 120 cells as connected components.

References
[Dechant2012] Pierre-Philippe Dechant.
Clifford algebra unveils a surprising geometric significance of quaternionic root systems of
Coxeter groups.
Preprint, version 1, 2012. arxiv:1205.1451

[CuntzEtAl2022] Michael Cuntz, Sophia Elia and Jean-Philippe Labbe.
Congruence Normality of Simplicial Hyperplane Arrangements via Oriented Matroids.
Annals of Combinatorics 26, 1-85, 2022. doi:10.1007/s00026-021-00555-2

[FullerIcosahedron1997] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Estate of R. Buckminster Fuller, electronic edition, 1997.
-/
set_option autoImplicit false
namespace Synergetics.H3
open Coxeter
noncomputable section

/-- Take the positive golden ratio. -/
def phi : ℝ := (1+Real.sqrt 5)/2

/-- The square of the golden ratio is one more than the ratio. -/
theorem phi_eq : phi^2 = phi+1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

/-- Bound the golden ratio strictly between three halves and five thirds. -/
theorem phi_bounds : (3:ℝ)/2 < phi ∧ phi < 5/3 := by
  unfold phi
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

/-- The golden ratio is positive. -/
private theorem phi_pos : 0 < phi := by linarith [phi_bounds.1]

/-- Test whether the first weighted coordinate exceeds the other two combined. -/
def X (x y z : ℝ) : ℝ := (phi+1)*x - phi*y - z
/-- Test whether the second weighted coordinate exceeds the other two combined. -/
def Y (x y z : ℝ) : ℝ := phi*y - (phi+1)*x - z
/-- Test whether the third coordinate exceeds the two weighted terms combined. -/
def Z (x y z : ℝ) : ℝ := z - (phi+1)*x - phi*y

/-- A pattern gives the three row labels in cyclic coordinate order. -/
abbrev Pattern := Fin 4 × Fin 4 × Fin 4
/-- Use one Boolean for the sign of each coordinate. -/
abbrev Octant := Bool × Bool × Bool
/-- Pair an octant with the three labels for the remaining planes. -/
abbrev Code := Octant × Pattern

/-- Zero represents a negative value for each of the three tests.
States 1, 2 and 3 record which of the three values is positive. -/
def row (i : Fin 4) (x y z : ℝ) : Prop :=
  (if i=1 then 0 < X x y z else X x y z < 0) ∧
  (if i=2 then 0 < Y x y z else Y x y z < 0) ∧
  (if i=3 then 0 < Z x y z else Z x y z < 0)

/-- Require positive coordinates and the prescribed labels in all three cyclic orders. -/
def fits (a : Pattern) (x y z : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ row a.1 x y z ∧ row a.2.1 y z x ∧ row a.2.2 z x y

/-- Keep a coordinate or reverse its sign according to the chosen Boolean. -/
def orient (b : Bool) (x : ℝ) : ℝ := if b then x else -x

/-- Apply the octant signs and then test the three cyclic rows. -/
def matchesCode (p : Point) (c : Code) : Prop :=
  fits c.2 (orient c.1.1 (p 0)) (orient c.1.2.1 (p 1)) (orient c.1.2.2 (p 2))

/-- List the realizable row triples in the positive octant. -/
def patterns : List Pattern :=
  [(0,0,1),(0,1,0),(1,0,0),
   (0,1,1),(1,1,0),(1,0,1),
   (0,2,1),(2,1,0),(1,0,2),
   (1,1,2),(1,2,1),(2,1,1),
   (1,3,2),(3,2,1),(2,1,3)]

/-- The list contains fifteen entries without repetitions. -/
theorem pattern_count : patterns.length = 15 ∧ patterns.Nodup := by decide

set_option synthInstance.maxSize 2048 in
/-- Exhaust triples satisfying the necessary cyclic implications and the restrictions on label one. -/
private theorem finite_table :
    ∀ a b c : Fin 4, (a=1 ∨ b=1 ∨ c=1) → ¬(a=1 ∧ b=1 ∧ c=1) →
    (a=2 → b=1) → (a=3 → b=2) →
    (b=2 → c=1) → (b=3 → c=2) →
    (c=2 → a=1) → (c=3 → a=2) → (a,b,c) ∈ patterns := by
  decide +kernel

/-- Under a row constraint the first test is positive exactly at label one. -/
private theorem rowX {i : Fin 4} {x y z : ℝ} (h : row i x y z) :
    i=1 ↔ 0 < X x y z := by
  have e := h.1
  split at e
  · exact iff_of_true (by assumption) e
  · exact iff_of_false (by assumption) (not_lt.mpr e.le)

/-- Under a row constraint the second test is positive exactly at label two. -/
private theorem rowY {i : Fin 4} {x y z : ℝ} (h : row i x y z) :
    i=2 ↔ 0 < Y x y z := by
  have e := h.2.1
  split at e
  · exact iff_of_true (by assumption) e
  · exact iff_of_false (by assumption) (not_lt.mpr e.le)

/-- Under a row constraint the third test is positive exactly at label three. -/
private theorem rowZ {i : Fin 4} {x y z : ℝ} (h : row i x y z) :
    i=3 ↔ 0 < Z x y z := by
  have e := h.2.2
  split at e
  · exact iff_of_true (by assumption) e
  · exact iff_of_false (by assumption) (not_lt.mpr e.le)

/-- Dominance in the second or third position forces the corresponding label in the next cyclic row. -/
private theorem next_row {i j : Fin 4} {x y z : ℝ} (hx : 0 < x)
    (a : row i x y z) (b : row j y z x) : (i=2 → j=1) ∧ (i=3 → j=2) := by
  have hx' := mul_pos phi_pos hx
  -- Use the golden-ratio identity to relate a dominance test to the next cyclic test.
  have f := congrArg (fun u : ℝ => u*x) phi_eq
  have g := congrArg (fun u : ℝ => u*y) phi_eq
  dsimp only at f g
  constructor
  · intro e
    apply (rowX b).mpr
    have h := mul_pos phi_pos ((rowY a).mp e)
    unfold X Y at *
    linarith only [h,hx',f,g]
  · intro e
    apply (rowY b).mpr
    have h := mul_pos phi_pos ((rowZ a).mp e)
    unfold Y Z at *
    linarith only [h,hx',f,g]

/-- Every positive point passing all three rows has a listed pattern. -/
theorem necessary {a : Pattern} {x y z : ℝ} (h : fits a x y z) : a ∈ patterns := by
  obtain ⟨i,j,k⟩ := a
  obtain ⟨hx,hy,hz,ha,hb,hc⟩ := h
  obtain ⟨a,b⟩ := next_row hx ha hb
  obtain ⟨c,d⟩ := next_row hy hb hc
  obtain ⟨e,f⟩ := next_row hz hc ha
  -- The three first tests sum to zero, ruling out both uniform strict signs.
  have total : X x y z + X y z x + X z x y = 0 := by unfold X; ring
  refine finite_table i j k ?_ ?_ a b c d e f
  · by_contra! hn
    obtain ⟨u,v,w⟩ := hn
    have h₁ := ha.1
    have h₂ := hb.1
    have h₃ := hc.1
    simp only [u,v,w,if_false] at h₁ h₂ h₃
    linarith
  · rintro ⟨i₁,j₁,k₁⟩
    linarith [(rowX ha).mp i₁, (rowX hb).mp j₁, (rowX hc).mp k₁]


/-- Rotating both the coordinates and row labels preserves a fit. -/
private theorem cycle {i j k : Fin 4} {x y z : ℝ} (h : fits (i,j,k) x y z) :
    fits (j,k,i) y z x := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨b,c,a,e,f,d⟩

set_option maxHeartbeats 1500000 in
/-- Give positive coordinates realizing each listed pattern. -/
theorem sufficient {a : Pattern} (h : a ∈ patterns) : ∃ x y z, fits a x y z := by
  -- Give one small integer witness for each of the five cyclic families.
  have h₁ : fits (0,0,1) 1 1 2 := by
    simp (config := {decide := true}) [fits,row,X,Y,Z]
    all_goals repeat' first | constructor | linarith [phi_bounds.1,phi_bounds.2]
  have h₂ : fits (0,1,1) 1 2 2 := by
    simp (config := {decide := true}) [fits,row,X,Y,Z]
    all_goals repeat' first | constructor | linarith [phi_bounds.1,phi_bounds.2]
  have h₃ : fits (0,2,1) 1 1 3 := by
    simp (config := {decide := true}) [fits,row,X,Y,Z]
    all_goals repeat' first | constructor | linarith [phi_bounds.1,phi_bounds.2]
  have h₄ : fits (1,1,2) 3 2 1 := by
    simp (config := {decide := true}) [fits,row,X,Y,Z]
    all_goals repeat' first | constructor | linarith [phi_bounds.1,phi_bounds.2]
  have h₅ : fits (1,3,2) 5 1 1 := by
    simp (config := {decide := true}) [fits,row,X,Y,Z]
    all_goals repeat' first | constructor | linarith [phi_bounds.1,phi_bounds.2]
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at h
  -- Rotate the witnesses to cover the other ten patterns.
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,h₁⟩
  · exact ⟨_,_,_,cycle h₁⟩
  · exact ⟨_,_,_,cycle (cycle h₁)⟩
  · exact ⟨_,_,_,h₂⟩
  · exact ⟨_,_,_,cycle h₂⟩
  · exact ⟨_,_,_,cycle (cycle h₂)⟩
  · exact ⟨_,_,_,h₃⟩
  · exact ⟨_,_,_,cycle h₃⟩
  · exact ⟨_,_,_,cycle (cycle h₃)⟩
  · exact ⟨_,_,_,h₄⟩
  · exact ⟨_,_,_,cycle h₄⟩
  · exact ⟨_,_,_,cycle (cycle h₄)⟩
  · exact ⟨_,_,_,h₅⟩
  · exact ⟨_,_,_,cycle h₅⟩
  · exact ⟨_,_,_,cycle (cycle h₅)⟩


/-- Positive scaling preserves each row of strict sign tests. -/
private theorem scale_row (i : Fin 4) (x y z k : ℝ) (hk : 0 < k) :
    row i (k*x) (k*y) (k*z) ↔ row i x y z := by
  have f : X (k*x) (k*y) (k*z) = k * X x y z := by unfold X; ring
  have g : Y (k*x) (k*y) (k*z) = k * Y x y z := by unfold Y; ring
  have h : Z (k*x) (k*y) (k*z) = k * Z x y z := by unfold Z; ring
  have hn (t : ℝ) : k*t < 0 ↔ t < 0 := by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hk, neg_pos]
  simp only [row,f,g,h,mul_pos_iff_of_pos_left hk,hn]

/-- Applying the same sign twice restores the coordinate. -/
private theorem orient_twice (b : Bool) (x : ℝ) :
    orient b (orient b x) = x := by cases b <;> simp [orient]

/-- Sign changes commute with scalar multiplication. -/
private theorem orient_mul (b : Bool) (k x : ℝ) :
    orient b (k*x) = k * orient b x := by cases b <;> simp [orient]

/-- Positive scaling preserves the entire code. -/
theorem matches_scale (p : Point) (c : Code) (k : ℝ) (hk : 0 < k) :
    matchesCode (k • p) c ↔ matchesCode p c := by
  simp only [matchesCode,Pi.smul_apply,smul_eq_mul,orient_mul,fits,
    mul_pos_iff_of_pos_left hk,scale_row _ _ _ _ _ hk]

/-- Collect the codes attained on the unit sphere. -/
def realized : Set Code := {c | ∃ p ∈ sphere, matchesCode p c}

/-- A code occurs on the sphere exactly when its row pattern is listed. -/
theorem realized_iff (c : Code) : c ∈ realized ↔ c.2 ∈ patterns := by
  constructor
  · rintro ⟨p,_,hp⟩
    exact necessary hp
  · intro h
    -- Start with positive coordinates, restore the chosen signs and normalize to the sphere.
    obtain ⟨x,y,z,hfit⟩ := sufficient h
    let p : Point := ![orient c.1.1 x,orient c.1.2.1 y,orient c.1.2.2 z]
    have hp : matchesCode p c := by
      change fits c.2 (orient c.1.1 (orient c.1.1 x)) (orient c.1.2.1 (orient c.1.2.1 y))
        (orient c.1.2.2 (orient c.1.2.2 z))
      rw [orient_twice,orient_twice,orient_twice]
      exact hfit
    have hx : p 0 ≠ 0 := by
      intro he
      have hx' : 0 < orient c.1.1 (p 0) := hp.1
      simp [he,orient] at hx'
    have hpos : 0 < norm2 p := by
      rw [norm2,Fin.sum_univ_three]
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)) (sq_nonneg _)
    exact ⟨radial p,radial_mem hpos,(matches_scale p c _ (inv_pos.mpr (Real.sqrt_pos.mpr hpos))).mpr hp⟩

/-- Count the fifteen patterns in each of the eight octants. -/
theorem chamber_count : realized.ncard = 120 := by
  have eq : realized = ((Finset.univ ×ˢ patterns.toFinset : Finset Code) : Set Code) := by
    ext c
    simp only [realized_iff,Finset.mem_coe,Finset.mem_product,Finset.mem_univ,
      true_and,List.mem_toFinset]
  rw [eq,Set.ncard_coe_finset,Finset.card_product,Finset.card_univ,
    List.toFinset_card_of_nodup pattern_count.2,pattern_count.1]
  simp [Octant,Fintype.card_prod]


/-- A coordinate can be made strictly positive by at most one sign choice. -/
private theorem orient_unique {b c : Bool} {x : ℝ}
    (h : 0 < orient b x) (k : 0 < orient c x) : b = c := by
  cases b <;> cases c <;> simp [orient] at * <;> linarith

/-- The three test signs determine the row label uniquely. -/
private theorem row_unique {i j : Fin 4} {x y z : ℝ} (a : row i x y z) (b : row j x y z) :
    i = j := by
  have h₁ := (rowX a).trans (rowX b).symm
  have h₂ := (rowY a).trans (rowY b).symm
  have h₃ := (rowZ a).trans (rowZ b).symm
  omega

/-- A point has at most one matching code. -/
theorem code_unique {p : Point} {c d : Code} (h : matchesCode p c) (k : matchesCode p d) :
    c = d := by
  obtain ⟨⟨a,b,e⟩,i,j,l⟩ := c
  obtain ⟨⟨f,g,u⟩,r,s,t⟩ := d
  simp only [matchesCode,fits] at h k
  obtain ⟨ha,hb,he,hi,hj,hl⟩ := h
  obtain ⟨hf,hg,hu,hr,hs,ht⟩ := k
  -- Strict positivity recovers the signs before the row labels are compared.
  obtain rfl := orient_unique ha hf
  obtain rfl := orient_unique hb hg
  obtain rfl := orient_unique he hu
  rw [row_unique hi hr,row_unique hj hs,row_unique hl ht]


/-- Evaluate the all-positive weighted form in one cyclic order. -/
def P (x y z : ℝ) : ℝ := (phi+1)*x + phi*y + z

/-- Require all four signed forms for this order to be nonzero. -/
def clean (x y z : ℝ) : Prop :=
  P x y z ≠ 0 ∧ X x y z ≠ 0 ∧ Y x y z ≠ 0 ∧ Z x y z ≠ 0

/-- Avoid all fifteen planes, with three coordinate normals and three cyclic
families of four normals. -/
def regular (p : Point) : Prop :=
  p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 2 ≠ 0 ∧ clean (p 0) (p 1) (p 2) ∧
    clean (p 1) (p 2) (p 0) ∧ clean (p 2) (p 0) (p 1)

/-- Changing any coordinate signs permutes the four zero tests. -/
private theorem clean_orient (a b c : Bool) (x y z : ℝ) :
    clean (orient a x) (orient b y) (orient c z) ↔ clean x y z := by
  -- Flipping a single coordinate permutes the forms up to sign.
  have first (x y z : ℝ) : clean (orient a x) y z ↔ clean x y z := by
    cases a
    · change clean (-x) y z ↔ clean x y z
      rw [clean,clean,
        show P (-x) y z = -X x y z by unfold P X; ring,
        show X (-x) y z = -P x y z by unfold X P; ring,
        show Y (-x) y z = -Z x y z by unfold Y Z; ring,
        show Z (-x) y z = -Y x y z by unfold Z Y; ring]
      simp only [neg_ne_zero]
      tauto
    · rfl
  have second (x y z : ℝ) : clean x (orient b y) z ↔ clean x y z := by
    cases b
    · change clean x (-y) z ↔ clean x y z
      rw [clean,clean,
        show P x (-y) z = -Y x y z by unfold P Y; ring,
        show X x (-y) z = -Z x y z by unfold X Z; ring,
        show Y x (-y) z = -P x y z by unfold Y P; ring,
        show Z x (-y) z = -X x y z by unfold Z X; ring]
      simp only [neg_ne_zero]
      tauto
    · rfl
  have third (x y z : ℝ) : clean x y (orient c z) ↔ clean x y z := by
    cases c
    · change clean x y (-z) ↔ clean x y z
      rw [clean,clean,
        show P x y (-z) = -Z x y z by unfold P Z; ring,
        show X x y (-z) = -Y x y z by unfold X Y; ring,
        show Y x y (-z) = -X x y z by unfold Y X; ring,
        show Z x y (-z) = -P x y z by unfold Z P; ring]
      simp only [neg_ne_zero]
      tauto
    · rfl
  rw [first,second,third]

/-- In positive coordinates avoiding the four planes is equivalent to having a row label. -/
private theorem possible {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    clean x y z ↔ ∃ i, row i x y z := by
  have u := mul_pos (show 0 < phi + 1 by linarith [phi_pos]) hx
  have v := mul_pos phi_pos hy
  -- At most one positive weighted term can exceed the sum of the other two.
  constructor
  · rintro ⟨_,a,b,c⟩
    rcases lt_or_gt_of_ne a with ax|ax
    · rcases lt_or_gt_of_ne b with ay|ay
      · rcases lt_or_gt_of_ne c with az|az
        · exact ⟨0, by simp (config := {decide := true}) [row,ax,ay,az]⟩
        · exact ⟨3, by simp (config := {decide := true}) [row,ax,ay,az]⟩
      · refine ⟨2,?_⟩
        have az : Z x y z < 0 := by unfold Z; unfold Y at ay; linarith
        simp (config := {decide := true}) [row,ax,ay,az]
    · refine ⟨1,?_⟩
      have ay : Y x y z < 0 := by unfold Y; unfold X at ax; linarith
      have az : Z x y z < 0 := by unfold Z; unfold X at ax; linarith
      simp (config := {decide := true}) [row,ax,ay,az]
  · rintro ⟨i,a,b,c⟩
    refine ⟨(show 0 < P x y z by unfold P; linarith).ne',?_,?_,?_⟩
    · split at a <;> first | exact a.ne | exact a.ne'
    · split at b <;> first | exact b.ne | exact b.ne'
    · split at c <;> first | exact c.ne | exact c.ne'

/-- A point misses every mirror exactly when some code matches it. -/
theorem regular_iff (p : Point) : regular p ↔ ∃ c, matchesCode p c := by
  -- Choose the octant signs to reduce all three rows to positive coordinates.
  have choose {x : ℝ} (h : x ≠ 0) : ∃ a, 0 < orient a x := by
    rcases lt_or_gt_of_ne h with t|t
    · exact ⟨false,neg_pos.mpr t⟩
    · exact ⟨true,t⟩
  have nn {x : ℝ} {a : Bool} (h : 0 < orient a x) : x ≠ 0 := by
    intro e
    simp [orient,e] at h
  constructor
  · rintro ⟨hx,hy,hz,u,v,w⟩
    obtain ⟨a,ha⟩ := choose hx
    obtain ⟨b,hb⟩ := choose hy
    obtain ⟨c,hc⟩ := choose hz
    obtain ⟨i,hi⟩ := (possible ha hb hc).mp ((clean_orient a b c _ _ _).mpr u)
    obtain ⟨j,hj⟩ := (possible hb hc ha).mp ((clean_orient b c a _ _ _).mpr v)
    obtain ⟨k,hk⟩ := (possible hc ha hb).mp ((clean_orient c a b _ _ _).mpr w)
    exact ⟨((a,b,c),i,j,k),ha,hb,hc,hi,hj,hk⟩
  · rintro ⟨⟨⟨a,b,c⟩,i,j,k⟩,ha,hb,hc,hi,hj,hk⟩
    exact ⟨nn ha, nn hb, nn hc,
      (clean_orient a b c _ _ _).mp ((possible ha hb hc).mpr ⟨i,hi⟩),
      (clean_orient b c a _ _ _).mp ((possible hb hc ha).mpr ⟨j,hj⟩),
      (clean_orient c a b _ _ _).mp ((possible hc ha hb).mpr ⟨k,hk⟩)⟩

/-- Intersect the cone for a code with the unit sphere. -/
def cell (c : Code) : Set Point := {p | p ∈ sphere ∧ matchesCode p c}

/-- Distinct realized codes give 120 distinct nonempty spherical cells. -/
theorem cells_count : (cell '' realized).ncard = 120 := by
  have inj : Set.InjOn cell realized := by
    rintro c ⟨p,hp,hc⟩ d _ e
    have h : p ∈ cell c := ⟨hp,hc⟩
    rw [e] at h
    exact code_unique hc h.2
  rw [Set.ncard_image_of_injOn inj,chamber_count]


/-- Require the points satisfying a predicate to form an open convex set. -/
private def Good (S : Point → Prop) : Prop :=
  IsOpen {p | S p} ∧ Convex ℝ {p | S p}

/-- Conjoining two such predicates intersects their open convex sets. -/
private theorem joinGood {S T : Point → Prop} (f : Good S) (g : Good T) :
    Good (fun p => S p ∧ T p) := ⟨f.1.inter g.1, f.2.inter g.2⟩

/-- Bundle continuity and preservation of all two-term linear combinations. -/
private def Form (f : Point → ℝ) : Prop := Continuous f ∧
    ∀ (x y : Point) (a b : ℝ), f (a • x + b • y) = a * f x + b * f y

/-- Reading one coordinate with either sign gives a continuous linear form. -/
private theorem form_coord (i : Fin 3) (d : Bool) : Form (fun p => orient d (p i)) := by
  cases d
  · change Form (fun p => -p i)
    refine ⟨by fun_prop,?_⟩
    intro x y a b
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · change Form (fun p => p i)
    exact ⟨by fun_prop, by intros; rfl⟩

/-- Strict positivity of a continuous linear form defines an open convex set. -/
private theorem posGood {f : Point → ℝ} (h : Form f) : Good (fun p => 0 < f p) := by
  refine ⟨isOpen_lt continuous_const h.1,?_⟩
  intro x hx y hy a b ha hb eq
  change 0 < f x at hx
  change 0 < f y at hy
  change 0 < f (a • x + b • y)
  rw [h.2]
  rcases eq_or_lt_of_le ha with t|t
  · have e : b = 1 := by linarith
    rw [← t,e,zero_mul,zero_add,one_mul]
    exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos t hx) (mul_nonneg hb hy.le)

/-- Either strict sign choice yields an open convex set. -/
private theorem testGood (d : Prop) [Decidable d] {f : Point → ℝ} (h : Form f) :
    Good (fun p => if d then 0 < f p else f p < 0) := by
  by_cases hd : d
  · simp only [hd,if_true]
    exact posGood h
  · have l : Form (fun p => -f p) := by
      refine ⟨h.1.neg,?_⟩
      intro x y a b
      simp only [h.2]
      ring
    simp only [hd,if_false]
    simpa only [neg_pos] using posGood l

/-- Combine the linear tests in one row into an open convex region. -/
private theorem rowGood (i : Fin 4) {x y z : Point → ℝ} (hx : Form x) (hy : Form y)
    (hz : Form z) : Good (fun p => row i (x p) (y p) (z p)) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  unfold row
  apply joinGood
  · apply testGood (i=1)
    unfold X
    exact ⟨by fun_prop, by intros; simp only [ha,hb,hc]; ring⟩
  apply joinGood
  · apply testGood (i=2)
    unfold Y
    exact ⟨by fun_prop, by intros; simp only [ha,hb,hc]; ring⟩
  · apply testGood (i=3)
    unfold Z
    exact ⟨by fun_prop, by intros; simp only [ha,hb,hc]; ring⟩

/-- The cone of points matching a given code is open and convex. -/
private theorem coneGood (c : Code) : Good (fun p => matchesCode p c) := by
  have a := form_coord 0 c.1.1
  have b := form_coord 1 c.1.2.1
  have d := form_coord 2 c.1.2.2
  exact joinGood (posGood a) (joinGood (posGood b) (joinGood (posGood d)
    (joinGood (rowGood c.2.1 a b d)
      (joinGood (rowGood c.2.2.1 b d a) (rowGood c.2.2.2 d a b)))))

/-- Squared length is continuous in the three coordinates. -/
private theorem continuous_norm2 : Continuous norm2 := by
  have h : norm2 = fun p => p 0 ^2 + p 1 ^2 + p 2 ^2 := by funext p; rw [norm2,Fin.sum_univ_three]
  rw [h]
  fun_prop

/-- Radial projection of the convex cone connects any two points in a realized cell. -/
theorem cell_path_connected {c : Code} (h : c ∈ realized) : IsPathConnected (cell c) := by
  obtain ⟨p,_,h⟩ := h
  -- Normalize the cone without passing through zero, since every matched coordinate has a strict sign.
  let C := {x | matchesCode x c}
  have pos (x) (hx : x ∈ C) : 0 < norm2 x := by
    have hn := ((regular_iff x).mpr ⟨c,hx⟩).1
    rw [norm2,Fin.sum_univ_three]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)) (sq_nonneg _)
  have cont : ContinuousOn radial C :=
    (continuous_norm2.sqrt.continuousOn.inv₀
      (fun x hx => (Real.sqrt_pos.mpr (pos x hx)).ne')).smul continuousOn_id
  have pc : IsPathConnected C := (coneGood c).2.isPathConnected ⟨p,h⟩
  have image : cell c = radial '' C := by
    ext x
    constructor
    · rintro ⟨hx,hs⟩
      refine ⟨x,hs,?_⟩
      change norm2 x = 1 at hx
      rw [radial,hx,Real.sqrt_one,inv_one,one_smul]
    · rintro ⟨y,hy,rfl⟩
      exact ⟨radial_mem (pos _ hy),
        (matches_scale y c _ (inv_pos.mpr (Real.sqrt_pos.mpr (pos y hy)))).mpr hy⟩
  rw [image]
  exact pc.image' cont


/-- Keep exactly the points on the sphere that miss the fifteen mirrors. -/
def complement : Set Point := {p | p ∈ sphere ∧ regular p}

/-- A connected subset of the complement cannot contain two distinct codes. -/
private theorem code_on_connected {s : Set Point} {p q : Point} {c : Code}
    (sub : s ⊆ complement) (hc : IsPreconnected s) (hp : p ∈ s) (hq : q ∈ s)
    (ha : matchesCode p c) : matchesCode q c := by
  -- Separate this code from the open union of every other code.
  let U := {x | matchesCode x c}
  let V := ⋃ d : Code, ⋃ (_ : d ≠ c), {x | matchesCode x d}
  have vo : IsOpen V := isOpen_iUnion (fun d => isOpen_iUnion (fun _ => (coneGood d).1))
  have cover : s ⊆ U ∪ V := by
    intro x hx
    obtain ⟨d,hd⟩ := (regular_iff x).mp (sub hx).2
    by_cases h : d = c
    · subst d
      exact Or.inl hd
    · exact Or.inr (Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨h,hd⟩⟩)
  rcases cover hq with h|h
  · exact h
  · obtain ⟨x,_,hu,hv⟩ := hc U V (coneGood c).1 vo cover ⟨p,hp,ha⟩ ⟨q,hq,h⟩
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hv
    obtain ⟨ne,hx⟩ := Set.mem_iUnion.mp hd
    exact False.elim (ne (code_unique hx hu))

/-- A cell containing a point is exactly its connected component in the complement. -/
theorem cell_component {p : Point} {c : Code} (h : p ∈ cell c) :
    cell c = connectedComponentIn complement p := by
  have sub : cell c ⊆ complement := fun x hx => ⟨hx.1,(regular_iff x).mpr ⟨c,hx.2⟩⟩
  apply Set.Subset.antisymm
  · have pc := (cell_path_connected (c := c) ⟨p,h⟩).isConnected.isPreconnected
    exact pc.subset_connectedComponentIn h sub
  · intro q hq
    have inc := connectedComponentIn_subset complement p
    exact ⟨(inc hq).1, code_on_connected inc isPreconnected_connectedComponentIn
      (mem_connectedComponentIn (sub h)) hq h.2⟩

/-- Collect all connected components after removing the mirrors from the sphere. -/
def regions : Set (Set Point) :=
  {s | ∃ p ∈ complement, connectedComponentIn complement p = s}

/-- The spherical complement has 120 connected regions. -/
theorem regions_count : regions.ncard = 120 := by
  -- Identify the collection of connected components with the image of the realized codes.
  have eq : regions = cell '' realized := by
    ext s
    constructor
    · rintro ⟨p,h,rfl⟩
      obtain ⟨c,hc⟩ := (regular_iff p).mp h.2
      exact ⟨c,⟨p,h.1,hc⟩,cell_component ⟨h.1,hc⟩⟩
    · rintro ⟨c,⟨p,hp,hc⟩,rfl⟩
      exact ⟨p,⟨hp,(regular_iff p).mpr ⟨c,hc⟩⟩,(cell_component ⟨hp,hc⟩).symm⟩
  rw [eq,cells_count]

end
end Synergetics.H3
