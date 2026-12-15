import Mathlib.Tactic.Abel
import Synergetics.Space
import Mathlib.NumberTheory.Real.Irrational

/-!
# A Penrose vertex model and the obstruction to periods

Two oblique coordinate systems use bases (1,ζ) and (1,ζ²), respectively,
for a primitive fifth root ζ. In these bases the coefficients are real
quadratic numbers. The closed window is the projection of the unit
five-cube cut at heights 1, 2, 3 and 4. Boundary points are retained.
No tile matching or rhombus reconstruction is assumed.
-/
set_option autoImplicit false
namespace Synergetics.Penrose
noncomputable section

def phi := (1+Real.sqrt 5)/2
def psi := (1-Real.sqrt 5)/2

theorem quadratic : phi^2 = phi+1 ∧ psi^2 = psi+1 := by
  unfold phi psi
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem conjugates : 1 < phi ∧ -1 < psi ∧ psi < 0 := by
  have p := Real.sqrt_nonneg 5
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  unfold phi psi
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem irr : Irrational phi ∧ Irrational psi := by
  have i : Irrational (Real.sqrt 5) := by
    simpa using (show Nat.Prime 5 by decide).irrational_sqrt
  constructor
  · simpa [phi] using (i.natCast_add 1).div_natCast (show (2:ℕ) ≠ 0 by decide)
  · simpa [psi,sub_eq_add_neg] using (i.neg.natCast_add 1).div_natCast
      (show (2:ℕ) ≠ 0 by decide)

abbrev Plane := ℝ × ℝ
abbrev Lift := Fin 5 → ℤ

/-- By the fifth cyclotomic relation the constant vector projects to zero. -/
def project (t : ℝ) (z : Fin 5 → ℝ) : Plane :=
  (z 0-z 2+z 3-z 4+t*(z 4-z 3), z 1-z 2+z 3-z 4+t*(z 2-z 3))

def loc (t : ℝ) (z : Lift) : Plane := project t (fun i => z i)

theorem loc_sub (t : ℝ) (x y : Lift) : loc t (x-y) = loc t x - loc t y := by
  ext <;> simp [loc,project] <;> ring

private theorem separate {t : ℝ} (h : Irrational t) {a b : ℤ} (eq : (a:ℝ)+t*b=0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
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
  rw [← sub_eq_zero, ← loc_sub] at eq ⊢
  generalize x-y = z at *
  have a := congrArg Prod.fst eq
  have b := congrArg Prod.snd eq
  simp only [loc,project,Prod.fst_zero,Prod.snd_zero] at a b
  have ax := separate h (a := z 0-z 2+z 3-z 4) (b := z 4-z 3) (by push_cast; exact a)
  have bx := separate h (a := z 1-z 2+z 3-z 4) (b := z 2-z 3) (by push_cast; exact b)
  have aa : (z 0:ℝ)-z 2+z 3-z 4 = 0 := by exact_mod_cast ax.1
  have bb : (z 1:ℝ)-z 2+z 3-z 4 = 0 := by exact_mod_cast bx.1
  have cc : (z 4:ℝ)-z 3 = 0 := by exact_mod_cast ax.2
  have dd : (z 2:ℝ)-z 3 = 0 := by exact_mod_cast bx.2
  simp [loc,project,aa,bb,cc,dd]

def NoPeriod (S : Set Plane) : Prop :=
  ∀ v : Plane, (∀ x ∈ S, x+v ∈ S) → v = 0

private theorem bounded_progression (a b R : ℝ) (h : ∀ n : ℕ, |a+n*b| ≤ R) : b = 0 := by
  by_contra hn
  obtain ⟨n,hn'⟩ := exists_nat_gt ((R+|a|)/|b|)
  have bound := (div_lt_iff₀ (abs_pos.mpr hn)).mp hn'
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
  have growing (n : ℕ) : ∃ z ∈ W, loc phi z = loc phi x + n • v ∧
      loc psi z = loc psi x + n • (loc psi y-loc psi x) := by
    induction n with
    | zero => exact ⟨x,hx,by simp⟩
    | succ n ih =>
      obtain ⟨z,hz,k,g⟩ := ih
      obtain ⟨w,hw',kk⟩ := hv _ ⟨z,hz,rfl⟩
      have diff : loc phi (w-z) = loc phi (y-x) := by rw [loc_sub,loc_sub,kk,e]; abel
      have same := conjugacy irr.1 psi diff
      rw [loc_sub,loc_sub] at same
      refine ⟨w,hw',by rw [kk,k,add_assoc,succ_nsmul],?_⟩
      rw [sub_eq_iff_eq_add.mp same,g,succ_nsmul]
      abel
  have bd (n : ℕ) : |(loc psi x).1 + n * ((loc psi y).1-(loc psi x).1)| ≤ R ∧
      |(loc psi x).2 + n * ((loc psi y).2-(loc psi x).2)| ≤ R := by
    obtain ⟨z,hz,_,g⟩ := growing n
    have l := hw z hz
    rw [g] at l
    simpa [nsmul_eq_mul] using l
  have eq : loc psi y = loc psi x :=
    Prod.ext (sub_eq_zero.mp (bounded_progression _ _ R (fun n => (bd n).1)))
      (sub_eq_zero.mp (bounded_progression _ _ R (fun n => (bd n).2)))
  have h := conjugacy irr.2 phi eq
  rw [e] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

def height {R : Type*} [Add R] (z : Fin 5 → R) : R := z 0+z 1+z 2+z 3+z 4

def accepted (z : Lift) : Prop :=
  1 ≤ height z ∧ height z ≤ 4 ∧
  ∃ w : Fin 5 → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
    height w = ((height z : ℤ):ℝ) ∧ project psi w = loc psi z

def vertices := loc phi '' {z | accepted z}

theorem sample : ((1,0) : Plane) ∈ vertices := by
  refine ⟨![1,0,0,0,0], ?_, ?_⟩
  · change accepted _
    refine ⟨by decide,by decide,![1,0,0,0,0],?_,?_,?_⟩
    · intro i
      fin_cases i <;> norm_num
    all_goals norm_num [project,loc,height,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  · norm_num [loc,project,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]

theorem aperiodic : NoPeriod vertices := by
  have ne : {z | accepted z}.Nonempty := by
    obtain ⟨z,hz,_⟩ := sample
    exact ⟨z,hz⟩
  apply bounded_window _ ne 5
  rintro z ⟨_,_,w,hw,_,h⟩
  rw [← h]
  have aux (i j : Fin 5) : |psi*(w i-w j)| ≤ 1 := by
    rw [abs_mul]
    apply mul_le_one₀ _ (abs_nonneg _) _
    · rw [abs_le]
      constructor <;> linarith [conjugates.2.1,conjugates.2.2]
    · rw [abs_le]
      constructor <;> linarith [(hw i).1,(hw i).2,(hw j).1,(hw j).2]
  simp only [project]
  have a := abs_le.mp (aux 4 3)
  have b := abs_le.mp (aux 2 3)
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [hw 0,hw 1,hw 2,hw 3,hw 4]

end
end Synergetics.Penrose
