import Synergetics.Penrose

/-!
# Inflation counts and the last step in a hierarchical aperiodicity proof

Hat counts follow the H,T,P,F convention in [SchirmannEtAl2024], combined author
copy, p. 9, Supplement I, equations (1)-(4). This checks integer identities of the
substitution. The geometric question of which adjacencies force the hierarchy
is separate.

The four entries of `hats` count hats within each type of patch.
A reflected hat counts once too. See [SchirmannEtAl2024],
Supplement I, Fig. S2(a) and (1)-(4). The two entries of `rhombs`
start from a single thick rhomb and use [FlickerEtAl2020], (1)-(3).
At every stage the H patch has as many hats as the square of the
next thick rhomb count. For T, use the current thick count instead.
The comparison concerns counts alone.

The separate result `hierarchical_aperiodicity` isolates the last
argument in [SmithEtAl2024], Theorem 2.1, p. 45. Each level needs
a marker, and distinct markers there must be at least the level
number apart. The rule can examine the entire relative pattern.
Recognizing such a hierarchy in an actual tiling remains a separate
geometric problem.

References
[SchirmannEtAl2024] Justin Schirmann, Selma Franca, Felix Flicker and Adolfo G. Grushin.
Physical Properties of an Aperiodic Monotile with Graphene-like Features, Chirality, and Zero
Modes.
Physical Review Letters 132, 086402, 2024. doi:10.1103/PhysRevLett.132.086402

[FlickerEtAl2020] Felix Flicker, Steven H. Simon and S. A. Parameswaran.
Classical Dimers on Penrose Tilings.
Physical Review X 10, 011005, 2020. doi:10.1103/PhysRevX.10.011005

[SmithEtAl2024] D. Smith, Joseph Samuel Myers, Craig S. Kaplan and Chaim Goodman-Strauss.
An aperiodic monotile.
Combinatorial Theory 4 (1), article 6, 2024. doi:10.5070/C64163843
-/
set_option autoImplicit false
namespace Synergetics.Inflation
open Penrose

/-- Thick and thin Penrose rhomb populations, starting at one thick rhomb. -/
def rhombs : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => let (x,y) := rhombs n; (2*x+y,x+y)

/-- The square of the thick count exceeds the sum of the mixed product and the thin count squared by
one. -/
theorem cassini (n : ℕ) :
    (rhombs n).1^2 = (rhombs n).1*(rhombs n).2 + (rhombs n).2^2 + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Expand both counts. The update preserves the quadratic difference.
    simp only [rhombs]
    nlinarith

/-- A weighted area scales by φ² at every inflation step. -/
theorem penrose_area (n : ℕ) :
    ((rhombs n).1:ℝ)*phi+(rhombs n).2 = phi*(phi^2)^n := by
  induction n with
  | zero => simp [rhombs]
  | succ n ih =>
    simp only [rhombs]
    push_cast
    -- Replace the accumulated scaling factor using the previous round.
    rw [pow_succ, ← mul_assoc, ← ih]
    have f := quadratic.1
    rw [f]
    nlinarith [congrArg (fun t => ((rhombs n).1:ℝ)*t) f]

/-- The exact stationary size ratio is incompatible with nonzero finite populations. -/
theorem no_rational_ratio {x y : ℕ} (hy : 0 < y) : (x:ℝ) ≠ phi*y := by
  intro he
  -- A positive denominator would express the golden ratio as a rational number.
  apply (irrational_iff_ne_rational phi).mp irr.1 x y (by exact_mod_cast hy.ne')
  push_cast
  exact (eq_div_iff (by positivity : (y:ℝ) ≠ 0)).mpr he.symm

/-- Four metatile populations measured in hats, including reflected hats. -/
structure Count where
  h : ℕ
  t : ℕ
  p : ℕ
  f : ℕ
  deriving DecidableEq, Repr

/-- Compute the four next patch sizes from the old ones by the hat substitution. -/
def inflate (c : Count) : Count :=
  ⟨3*c.h+c.t+3*c.p+3*c.f, c.h, 2*c.h+c.p+2*c.f, 2*c.h+c.p+3*c.f⟩

/-- Iterate the substitution starting from the four basic patches. -/
def hats : ℕ → Count
  | 0 => ⟨4,1,2,2⟩
  | n+1 => inflate (hats n)

/-- Check the first three rounds of the hat counts by direct evaluation. -/
theorem examples :
    hats 1 = ⟨25,4,14,16⟩ ∧ hats 2 = ⟨169,25,96,112⟩ ∧ hats 3 = ⟨1156,169,658,770⟩ :=
  by decide

/-- Exact arithmetic link between the two substitutions, with no geometric
identification of the two prototile systems. -/
def relation (c : Count) (x y : ℕ) : Prop :=
  c.h = (2*x+y)^2 ∧ c.t = x^2 ∧
  3*c.p+2*x^2 = 2*(2*x+y)^2 ∧
  3*c.f+6*x*(2*x+y) = 4*(2*x+y)^2 + 2*x^2

/-- One round on both sides preserves all four equalities linking the counts. -/
private theorem compatible (c : Count) (x y : ℕ) (h : relation c x y) :
    relation (inflate c) (2*x+y) (x+y) := by
  rcases h with ⟨a,b,d,e⟩
  simp only [relation,inflate]
  -- Use all four old equalities before comparing the new coordinates.
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

/-- All four equalities hold from the initial patches onward. -/
theorem hat_rhomb (n : ℕ) : relation (hats n) (rhombs n).1 (rhombs n).2 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih => exact compatible _ _ _ ih

/-- H and T have square populations from consecutive thick rhomb counts. -/
theorem square_population (n : ℕ) : (hats n).h = (rhombs (n+1)).1^2 ∧
    (hats n).t = (rhombs n).1^2 :=
  ⟨(hat_rhomb n).1,(hat_rhomb n).2.1⟩

/-- A second order nonhomogeneous recurrence for the H population. -/
theorem hat_recurrence (n : ℕ) :
    (hats (n+2)).h + (hats n).h + 2 = 7*(hats (n+1)).h := by
  rw [(square_population _).1, (square_population n).1, (square_population (n+1)).1]
  -- The constant term in the recurrence comes from the quadratic difference.
  have h := cassini n
  simp only [rhombs]
  nlinarith

/-- The thick count after n steps is at least n plus one. -/
theorem growing (n : ℕ) : n+1 ≤ (rhombs n).1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    -- The next thick count gains at least one since the current count is positive.
    simp only [rhombs]
    omega

/-- A marker rule sees only the pattern relative to the queried point. -/
def view (S : Set Plane) (p : Plane) : Set Plane := {x | p+x ∈ S}

/-- A deterministic, translation-equivariant level-by-level recognition rule. -/
def marks (S : Set Plane) (rule : ℕ → Set Plane → Prop) : ℕ → Set Plane
  | 0 => S
  | n+1 => {p | rule n (view (marks S rule n) p)}

/-- Translation by this vector preserves membership at every point in both directions. -/
def Period (S : Set Plane) (v : Plane) : Prop := ∀ p, p+v ∈ S ↔ p ∈ S

/-- A period of the initial set remains a period of every successive marker set. -/
theorem inherited {S : Set Plane} {v : Plane} (hv : Period S v)
    (rule : ℕ → Set Plane → Prop) (n : ℕ) : Period (marks S rule n) v := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro p
    -- The old period makes the two relative views equal point by point.
    have eq : view (marks S rule n) (p+v) = view (marks S rule n) p := by
      ext x
      change p+v+x ∈ marks S rule n ↔ p+x ∈ marks S rule n
      rw [add_right_comm,ih]
    change rule n (view (marks S rule n) (p+v)) ↔ rule n (view (marks S rule n) p)
    rw [eq]

/-- Recognizable markers that persist and spread apart rule out every
single nonzero period. This lemma isolates the geometric hypotheses needed
from a proof of forced composition in a particular monotile. -/
theorem hierarchical_aperiodicity {S : Set Plane} (rule : ℕ → Set Plane → Prop)
    (persist : ∀ n, (marks S rule n).Nonempty)
    (apart : ∀ n, ∀ p ∈ marks S rule n, ∀ q ∈ marks S rule n,
        p ≠ q → (n:ℝ) ≤ ‖p-q‖) {v : Plane} (hv : Period S v) : v = 0 := by
  by_contra nz
  -- Pick a level larger than the length of the proposed period.
  obtain ⟨n,hn⟩ := exists_nat_gt ‖v‖
  obtain ⟨x,hx⟩ := persist n
  have ht := (inherited hv rule n x).mpr hx
  have ne : x+v ≠ x := by simpa using nz
  -- The chosen marker and its translate are distinct and too close.
  have d := apart n _ ht x hx ne
  rw [add_sub_cancel_left] at d
  exact not_le_of_gt hn d

end Synergetics.Inflation
