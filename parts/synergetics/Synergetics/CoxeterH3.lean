import Synergetics.CoxeterCircles
import Mathlib.Data.Finset.Prod

/-!
# The fifteen mirror planes of H₃

Inside each signed octant use positive coordinates x,y,z. The four
projective sign choices for (φ+1,φ,1) give one strictly positive form
and three dominance tests. Repeat cyclically. Thus the sign classes
record the three coordinate signs and the three resulting states.
-/
set_option autoImplicit false
namespace Synergetics.H3
open Coxeter
noncomputable section

def phi : ℝ := (1+Real.sqrt 5)/2

theorem phi_eq : phi^2 = phi+1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem phi_bounds : (3:ℝ)/2 < phi ∧ phi < 5/3 := by
  unfold phi
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

private theorem phi_pos : 0 < phi := by linarith [phi_bounds.1]

def X (x y z : ℝ) : ℝ := (phi+1)*x - phi*y - z
def Y (x y z : ℝ) : ℝ := phi*y - (phi+1)*x - z
def Z (x y z : ℝ) : ℝ := z - (phi+1)*x - phi*y

abbrev Pattern := Fin 4 × Fin 4 × Fin 4
abbrev Octant := Bool × Bool × Bool
abbrev Code := Octant × Pattern

/-- Zero represents a negative value for each of the three tests.
States 1, 2 and 3 record which of the three values is positive. -/
def row (i : Fin 4) (x y z : ℝ) : Prop :=
  (if i=1 then 0 < X x y z else X x y z < 0) ∧
  (if i=2 then 0 < Y x y z else Y x y z < 0) ∧
  (if i=3 then 0 < Z x y z else Z x y z < 0)

def fits (a : Pattern) (x y z : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ row a.1 x y z ∧ row a.2.1 y z x ∧ row a.2.2 z x y

def orient (b : Bool) (x : ℝ) : ℝ := if b then x else -x

def matchesCode (p : Point) (c : Code) : Prop :=
  fits c.2 (orient c.1.1 (p 0)) (orient c.1.2.1 (p 1)) (orient c.1.2.2 (p 2))

def patterns : List Pattern :=
  [(0,0,1),(0,1,0),(1,0,0),
   (0,1,1),(1,1,0),(1,0,1),
   (0,2,1),(2,1,0),(1,0,2),
   (1,1,2),(1,2,1),(2,1,1),
   (1,3,2),(3,2,1),(2,1,3)]

theorem pattern_count : patterns.length = 15 ∧ patterns.Nodup := by decide

set_option synthInstance.maxSize 2048 in
private theorem finite_table :
    ∀ a b c : Fin 4, (a=1 ∨ b=1 ∨ c=1) → ¬(a=1 ∧ b=1 ∧ c=1) →
    (a=2 → b=1) → (a=3 → b=2) →
    (b=2 → c=1) → (b=3 → c=2) →
    (c=2 → a=1) → (c=3 → a=2) → (a,b,c) ∈ patterns := by
  decide +kernel

private theorem rowX {i : Fin 4} {x y z : ℝ} (h : row i x y z) :
    i=1 ↔ 0 < X x y z := by
  have e := h.1
  split at e
  · exact iff_of_true (by assumption) e
  · exact iff_of_false (by assumption) (not_lt.mpr e.le)

private theorem rowY {i : Fin 4} {x y z : ℝ} (h : row i x y z) :
    i=2 ↔ 0 < Y x y z := by
  have e := h.2.1
  split at e
  · exact iff_of_true (by assumption) e
  · exact iff_of_false (by assumption) (not_lt.mpr e.le)

private theorem rowZ {i : Fin 4} {x y z : ℝ} (h : row i x y z) :
    i=3 ↔ 0 < Z x y z := by
  have e := h.2.2
  split at e
  · exact iff_of_true (by assumption) e
  · exact iff_of_false (by assumption) (not_lt.mpr e.le)

private theorem next_row {i j : Fin 4} {x y z : ℝ} (hx : 0 < x)
    (a : row i x y z) (b : row j y z x) : (i=2 → j=1) ∧ (i=3 → j=2) := by
  have hx' := mul_pos phi_pos hx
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

theorem necessary {a : Pattern} {x y z : ℝ} (h : fits a x y z) : a ∈ patterns := by
  obtain ⟨i,j,k⟩ := a
  obtain ⟨hx,hy,hz,ha,hb,hc⟩ := h
  obtain ⟨a,b⟩ := next_row hx ha hb
  obtain ⟨c,d⟩ := next_row hy hb hc
  obtain ⟨e,f⟩ := next_row hz hc ha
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


private theorem cycle {i j k : Fin 4} {x y z : ℝ} (h : fits (i,j,k) x y z) :
    fits (j,k,i) y z x := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨b,c,a,e,f,d⟩

set_option maxHeartbeats 1500000 in
theorem sufficient {a : Pattern} (h : a ∈ patterns) : ∃ x y z, fits a x y z := by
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


private theorem scale_row (i : Fin 4) (x y z k : ℝ) (hk : 0 < k) :
    row i (k*x) (k*y) (k*z) ↔ row i x y z := by
  have f : X (k*x) (k*y) (k*z) = k * X x y z := by unfold X; ring
  have g : Y (k*x) (k*y) (k*z) = k * Y x y z := by unfold Y; ring
  have h : Z (k*x) (k*y) (k*z) = k * Z x y z := by unfold Z; ring
  have hn (t : ℝ) : k*t < 0 ↔ t < 0 := by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hk, neg_pos]
  simp only [row,f,g,h,mul_pos_iff_of_pos_left hk,hn]

private theorem orient_twice (b : Bool) (x : ℝ) :
    orient b (orient b x) = x := by cases b <;> simp [orient]

private theorem orient_mul (b : Bool) (k x : ℝ) :
    orient b (k*x) = k * orient b x := by cases b <;> simp [orient]

theorem matches_scale (p : Point) (c : Code) (k : ℝ) (hk : 0 < k) :
    matchesCode (k • p) c ↔ matchesCode p c := by
  simp only [matchesCode,Pi.smul_apply,smul_eq_mul,orient_mul,fits,
    mul_pos_iff_of_pos_left hk,scale_row _ _ _ _ _ hk]

def realized : Set Code := {c | ∃ p ∈ sphere, matchesCode p c}

theorem realized_iff (c : Code) : c ∈ realized ↔ c.2 ∈ patterns := by
  constructor
  · rintro ⟨p,_,hp⟩
    exact necessary hp
  · intro h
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

theorem chamber_count : realized.ncard = 120 := by
  have eq : realized = ((Finset.univ ×ˢ patterns.toFinset : Finset Code) : Set Code) := by
    ext c
    simp only [realized_iff,Finset.mem_coe,Finset.mem_product,Finset.mem_univ,
      true_and,List.mem_toFinset]
  rw [eq,Set.ncard_coe_finset,Finset.card_product,Finset.card_univ,
    List.toFinset_card_of_nodup pattern_count.2,pattern_count.1]
  simp [Octant,Fintype.card_prod]


private theorem orient_unique {b c : Bool} {x : ℝ}
    (h : 0 < orient b x) (k : 0 < orient c x) : b = c := by
  cases b <;> cases c <;> simp [orient] at * <;> linarith

private theorem row_unique {i j : Fin 4} {x y z : ℝ} (a : row i x y z) (b : row j x y z) :
    i = j := by
  have h₁ := (rowX a).trans (rowX b).symm
  have h₂ := (rowY a).trans (rowY b).symm
  have h₃ := (rowZ a).trans (rowZ b).symm
  omega

theorem code_unique {p : Point} {c d : Code} (h : matchesCode p c) (k : matchesCode p d) :
    c = d := by
  obtain ⟨⟨a,b,e⟩,i,j,l⟩ := c
  obtain ⟨⟨f,g,u⟩,r,s,t⟩ := d
  simp only [matchesCode,fits] at h k
  obtain ⟨ha,hb,he,hi,hj,hl⟩ := h
  obtain ⟨hf,hg,hu,hr,hs,ht⟩ := k
  obtain rfl := orient_unique ha hf
  obtain rfl := orient_unique hb hg
  obtain rfl := orient_unique he hu
  rw [row_unique hi hr,row_unique hj hs,row_unique hl ht]


def P (x y z : ℝ) : ℝ := (phi+1)*x + phi*y + z

def clean (x y z : ℝ) : Prop :=
  P x y z ≠ 0 ∧ X x y z ≠ 0 ∧ Y x y z ≠ 0 ∧ Z x y z ≠ 0

/-- Avoid all fifteen planes, with three coordinate normals and three cyclic
families of four normals. -/
def regular (p : Point) : Prop :=
  p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 2 ≠ 0 ∧ clean (p 0) (p 1) (p 2) ∧
    clean (p 1) (p 2) (p 0) ∧ clean (p 2) (p 0) (p 1)

private theorem clean_orient (a b c : Bool) (x y z : ℝ) :
    clean (orient a x) (orient b y) (orient c z) ↔ clean x y z := by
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

private theorem possible {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    clean x y z ↔ ∃ i, row i x y z := by
  have u := mul_pos (show 0 < phi + 1 by linarith [phi_pos]) hx
  have v := mul_pos phi_pos hy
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

theorem regular_iff (p : Point) : regular p ↔ ∃ c, matchesCode p c := by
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

def cell (c : Code) : Set Point := {p | p ∈ sphere ∧ matchesCode p c}

theorem cells_count : (cell '' realized).ncard = 120 := by
  have inj : Set.InjOn cell realized := by
    rintro c ⟨p,hp,hc⟩ d _ e
    have h : p ∈ cell c := ⟨hp,hc⟩
    rw [e] at h
    exact code_unique hc h.2
  rw [Set.ncard_image_of_injOn inj,chamber_count]


private def Good (S : Point → Prop) : Prop :=
  IsOpen {p | S p} ∧ Convex ℝ {p | S p}

private theorem joinGood {S T : Point → Prop} (f : Good S) (g : Good T) :
    Good (fun p => S p ∧ T p) := ⟨f.1.inter g.1, f.2.inter g.2⟩

private def Form (f : Point → ℝ) : Prop := Continuous f ∧
    ∀ (x y : Point) (a b : ℝ), f (a • x + b • y) = a * f x + b * f y

private theorem form_coord (i : Fin 3) (d : Bool) : Form (fun p => orient d (p i)) := by
  cases d
  · change Form (fun p => -p i)
    refine ⟨by fun_prop,?_⟩
    intro x y a b
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · change Form (fun p => p i)
    exact ⟨by fun_prop, by intros; rfl⟩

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

private theorem coneGood (c : Code) : Good (fun p => matchesCode p c) := by
  have a := form_coord 0 c.1.1
  have b := form_coord 1 c.1.2.1
  have d := form_coord 2 c.1.2.2
  exact joinGood (posGood a) (joinGood (posGood b) (joinGood (posGood d)
    (joinGood (rowGood c.2.1 a b d)
      (joinGood (rowGood c.2.2.1 b d a) (rowGood c.2.2.2 d a b)))))

private theorem continuous_norm2 : Continuous norm2 := by
  have h : norm2 = fun p => p 0 ^2 + p 1 ^2 + p 2 ^2 := by funext p; rw [norm2,Fin.sum_univ_three]
  rw [h]
  fun_prop

theorem cell_path_connected {c : Code} (h : c ∈ realized) : IsPathConnected (cell c) := by
  obtain ⟨p,_,h⟩ := h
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


def complement : Set Point := {p | p ∈ sphere ∧ regular p}

private theorem code_on_connected {s : Set Point} {p q : Point} {c : Code}
    (sub : s ⊆ complement) (hc : IsPreconnected s) (hp : p ∈ s) (hq : q ∈ s)
    (ha : matchesCode p c) : matchesCode q c := by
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

def regions : Set (Set Point) :=
  {s | ∃ p ∈ complement, connectedComponentIn complement p = s}

theorem regions_count : regions.ncard = 120 := by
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
