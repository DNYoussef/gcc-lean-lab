import Mathlib.Tactic.Abel
import Synergetics.Space
import Mathlib.NumberTheory.Real.Irrational

/-!
# A Penrose vertex model and the obstruction to periods

Each of the two oblique bases pairs 1 with either a primitive fifth root of unity
or its square. For integer addresses the projected coordinates lie in the field
generated over the rationals by the square root of five. The closed window projects
the slices of the unit five-cube at heights 1, 2, 3 and 4. It retains boundary points.
No tile matching or rhombus reconstruction is assumed.

The four heights in `accepted` correspond to the slices in
[DeBruijn1981], section 8, pp. 50-52. See [DengMoody2009], p. 16,
for their order. De Bruijn uses an open cube and a regular pentagrid.
Here even the cube corner in `sample` is allowed.

A forward translation taking the set into itself can be repeated.
By `conjugacy` each step has a fixed internal displacement, so both
coordinates stay bounded only if that displacement vanishes. This
is the window argument just before Theorem 3.6 in [NagaiEtAl2021],
p. 18. The theorem there concerns substitution tilings. Our
`bounded_window` works with any nonempty set of lifts satisfying
the two bounds. The conclusion concerns the projected points.

References
[DeBruijn1981] N. G. de Bruijn.
Algebraic theory of Penrose's non-periodic tilings of the plane. I.
Proceedings A 84 (1), pp. 39-52, 1981. doi:10.1016/1385-7258(81)90016-0

[DengMoody2009] Xinghua Deng and Robert V. Moody.
How model sets can be determined by their two-point and three-point correlations.
Preprint, version 3, 2009. arxiv:0901.4381

[NagaiEtAl2021] Yasushi Nagai, Shigeki Akiyama and Jeong-Yup Lee.
On arithmetic progressions in non-periodic self-affine tilings.
Preprint, version 3, 2021. arxiv:2007.06005
-/
set_option autoImplicit false
namespace Synergetics.Penrose
noncomputable section

/-- The positive golden ratio used for the physical projection. -/
def phi := (1+Real.sqrt 5)/2
/-- The negative conjugate used for the internal projection. -/
def psi := (1-Real.sqrt 5)/2

/-- Both projection parameters satisfy the same quadratic equation. -/
theorem quadratic : phi^2 = phi+1 ∧ psi^2 = psi+1 := by
  unfold phi psi
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

/-- The physical parameter exceeds one and the internal one lies between minus one and zero. -/
theorem conjugates : 1 < phi ∧ -1 < psi ∧ psi < 0 := by
  have p := Real.sqrt_nonneg 5
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  unfold phi psi
  refine ⟨?_,?_,?_⟩ <;> nlinarith

/-- Both parameters inherit irrationality from the square root of five. -/
theorem irr : Irrational phi ∧ Irrational psi := by
  have i : Irrational (Real.sqrt 5) := by
    simpa using (show Nat.Prime 5 by decide).irrational_sqrt
  -- Add a rational constant and divide by two for each choice of sign.
  constructor
  · simpa [phi] using (i.natCast_add 1).div_natCast (show (2:ℕ) ≠ 0 by decide)
  · simpa [psi,sub_eq_add_neg] using (i.neg.natCast_add 1).div_natCast
      (show (2:ℕ) ≠ 0 by decide)

/-- A pair of real coefficients in the chosen oblique basis. -/
abbrev Plane := ℝ × ℝ
/-- An address with five integer coordinates. -/
abbrev Lift := Fin 5 → ℤ

/-- By the fifth cyclotomic relation the constant vector projects to zero. -/
def project (t : ℝ) (z : Fin 5 → ℝ) : Plane :=
  (z 0-z 2+z 3-z 4+t*(z 4-z 3), z 1-z 2+z 3-z 4+t*(z 2-z 3))

/-- Project an integer address at the chosen real parameter. -/
def loc (t : ℝ) (z : Lift) : Plane := project t (fun i => z i)

/-- Subtracting addresses subtracts their projected positions. -/
theorem loc_sub (t : ℝ) (x y : Lift) : loc t (x-y) = loc t x - loc t y := by
  ext <;> simp [loc,project] <;> ring

/-- An integer relation between one and an irrational parameter has two zero coefficients. -/
private theorem separate {t : ℝ} (h : Irrational t) {a b : ℤ} (eq : (a:ℝ)+t*b=0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    -- A nonzero second coefficient would express the parameter as a rational quotient.
    by_contra ne
    apply (irrational_iff_ne_rational t).mp h (-a) b ne
    rw [eq_div_iff (by exact_mod_cast ne : (b:ℝ) ≠ 0),Int.cast_neg]
    linarith
  subst b
  exact ⟨by simpa using eq,rfl⟩

/-- A physical displacement determines its internal displacement uniquely,
even though the integer representatives can differ by a diagonal translation. -/
theorem conjugacy {t : ℝ} (h : Irrational t) (u : ℝ) {x y : Lift}
    (eq : loc t x = loc t y) : loc u x = loc u y := by
  -- Pass to a difference of addresses whose projection vanishes.
  rw [← sub_eq_zero, ← loc_sub] at eq ⊢
  generalize x-y = z at *
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  simp only [loc,project,Prod.fst_zero,Prod.snd_zero] at a b
  -- Separate the constant and parameter terms in each coordinate.
  have ax := separate h (a := z 0-z 2+z 3-z 4) (b := z 4-z 3) (by push_cast; exact a)
  have bx := separate h (a := z 1-z 2+z 3-z 4) (b := z 2-z 3) (by push_cast; exact b)
  have aa : (z 0:ℝ)-z 2+z 3-z 4 = 0 := by exact_mod_cast ax.1
  have bb : (z 1:ℝ)-z 2+z 3-z 4 = 0 := by exact_mod_cast bx.1
  have cc : (z 4:ℝ)-z 3 = 0 := by exact_mod_cast ax.2
  have dd : (z 2:ℝ)-z 3 = 0 := by exact_mod_cast bx.2
  -- With all four coefficients zero the new parameter is arbitrary.
  simp [loc,project,aa,bb,cc,dd]

/-- Only zero can translate every member of the set back into the set. -/
def NoPeriod (S : Set Plane) : Prop :=
  ∀ v : Plane, (∀ x ∈ S, x+v ∈ S) → v = 0

/-- A real progression bounded in absolute value at every natural index has zero increment. -/
private theorem bounded_progression (a b R : ℝ) (h : ∀ n : ℕ, |a+n*b| ≤ R) : b = 0 := by
  by_contra hn
  -- Choose enough steps to exceed the bound plus the starting offset.
  obtain ⟨n,hn'⟩ := exists_nat_gt ((R+|a|)/|b|)
  have bound := (div_lt_iff₀ (abs_pos.mpr hn)).mp hn'
  -- The two endpoint bounds limit the size of the same multiple.
  have e : |(n:ℝ)*b| ≤ R+|a| := by
    have p := abs_sub (a+n*b) a
    simpa using p.trans (add_le_add_left (h n) |a|)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at e
  linarith

/-- Any nonempty restriction of the module with bounded star images works. -/
theorem bounded_window (W : Set Lift) (hne : W.Nonempty) (R : ℝ)
    (hw : ∀ z ∈ W, |(loc psi z).1| ≤ R ∧ |(loc psi z).2| ≤ R) :
    NoPeriod (loc phi '' W) := by
  obtain ⟨x,hx⟩ := hne
  intro v hv
  obtain ⟨y,hy,e⟩ := hv _ ⟨x,hx,rfl⟩
  -- Repeat the translation while recording the internal step fixed by the first pair.
  have growing (n : ℕ) : ∃ z ∈ W, loc phi z = loc phi x + n • v ∧
      loc psi z = loc psi x + n • (loc psi y-loc psi x) := by
    induction n with
    | zero => exact ⟨x,hx,by simp⟩
    | succ n ih =>
      obtain ⟨z,hz,k,g⟩ := ih
      obtain ⟨w,hw',kk⟩ := hv _ ⟨z,hz,rfl⟩
      -- Transfer the equality of physical steps to the internal plane.
      have diff : loc phi (w-z) = loc phi (y-x) := by rw [loc_sub,loc_sub,kk,e]; abel
      have same := conjugacy irr.1 psi diff
      rw [loc_sub,loc_sub] at same
      refine ⟨w,hw',by rw [kk,k,add_assoc,succ_nsmul],?_⟩
      rw [sub_eq_iff_eq_add.mp same,g,succ_nsmul]
      abel
  -- Each internal coordinate is a bounded arithmetic progression.
  have bd (n : ℕ) : |(loc psi x).1 + n * ((loc psi y).1-(loc psi x).1)| ≤ R ∧
      |(loc psi x).2 + n * ((loc psi y).2-(loc psi x).2)| ≤ R := by
    obtain ⟨z,hz,_,g⟩ := growing n
    have l := hw z hz
    rw [g] at l
    simpa [nsmul_eq_mul] using l
  -- Both steps vanish. Conjugacy in the other direction recovers zero physical displacement.
  have eq : loc psi y = loc psi x :=
    Prod.ext (sub_eq_zero.mp (bounded_progression _ _ R (fun n => (bd n).1)))
      (sub_eq_zero.mp (bounded_progression _ _ R (fun n => (bd n).2)))
  have h := conjugacy irr.2 phi eq
  rw [e] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

/-- The sum of the five coordinates, for both integer addresses and real cube points. -/
def height {R : Type*} [Add R] (z : Fin 5 → R) : R := z 0+z 1+z 2+z 3+z 4

/-- Match an address at heights one through four with a closed cube point of the same height and
internal projection. -/
def accepted (z : Lift) : Prop :=
  1 ≤ height z ∧ height z ≤ 4 ∧
  ∃ w : Fin 5 → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
    height w = ((height z : ℤ):ℝ) ∧ project psi w = loc psi z

/-- Physical images of all accepted addresses, including those on the window boundary. -/
def vertices := loc phi '' {z | accepted z}

/-- The first coordinate vector provides both a lift and its own cube witness. -/
theorem sample : ((1,0) : Plane) ∈ vertices := by
  refine ⟨![1,0,0,0,0], ?_, ?_⟩
  · change accepted _
    -- Use the same coordinates on each side of the acceptance test.
    refine ⟨by decide,by decide,![1,0,0,0,0],?_,?_,?_⟩
    · intro i
      fin_cases i <;> norm_num
    all_goals norm_num [project,loc,height,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  · norm_num [loc,project,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]

/-- The selected point set admits no nonzero forward translation. -/
theorem aperiodic : NoPeriod vertices := by
  have ne : {z | accepted z}.Nonempty := by
    obtain ⟨z,hz,_⟩ := sample
    exact ⟨z,hz⟩
  -- It suffices to bound both internal coordinates of each accepted address by five.
  apply bounded_window _ ne 5
  rintro z ⟨_,_,w,hw,_,h⟩
  rw [← h]
  -- A difference of cube coordinates and its product with the conjugate both have size at most one.
  have aux (i j : Fin 5) : |psi*(w i-w j)| ≤ 1 := by
    rw [abs_mul]
    apply mul_le_one₀ _ (abs_nonneg _) _
    · rw [abs_le]
      constructor <;> linarith [conjugates.2.1,conjugates.2.2]
    · rw [abs_le]
      constructor <;> linarith [(hw i).1,(hw i).2,(hw j).1,(hw j).2]
  -- Apply these bounds to the two coordinate formulas.
  simp only [project]
  have a := abs_le.mp (aux 4 3)
  have b := abs_le.mp (aux 2 3)
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [hw 0,hw 1,hw 2,hw 3,hw 4]

end
end Synergetics.Penrose
