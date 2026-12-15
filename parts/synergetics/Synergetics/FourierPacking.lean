import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Finite Fourier bounds for separated point sets

A finite nonnegative Fourier expansion bounds every finite code whose
nonzero differences lie where its kernel is nonpositive. We exhibit the
two contributions to the gap, recover the binary Plotkin and orthoplex
bounds, and verify sharp examples in lengths seven and eight.
-/

set_option autoImplicit false
namespace Synergetics.FourierPacking
noncomputable section

variable {G I : Type} [AddCommGroup G] [Fintype I]

/-- Real and imaginary parts of the modes. Only the real part of the
character subtraction identity is required by the argument. -/
structure Data (G I : Type) [AddCommGroup G] where
  mean : ℝ
  weight : I → ℝ
  re : I → G → ℝ
  im : I → G → ℝ
  mean_pos : 0 < mean
  weight_nn : ∀ i, 0 ≤ weight i
  re_zero : ∀ i, re i 0 = 1
  subtract : ∀ i x y, re i (x-y) = re i x * re i y + im i x * im i y

/-- Ordinary Fourier modes with an additive phase in radians. -/
def trigonometric (phase : I → G →+ ℝ) (a : ℝ) (w : I → ℝ)
    (ha : 0 < a) (hw : ∀ i, 0 ≤ w i) : Data G I where
  mean := a
  weight := w
  re i x := Real.cos (phase i x)
  im i x := Real.sin (phase i x)
  mean_pos := ha
  weight_nn := hw
  re_zero i := by simp
  subtract i x y := by rw [map_sub,Real.cos_sub]

variable (D : Data G I) (C : Finset G)

def kernel (x : G) : ℝ := D.mean + ∑ i, D.weight i * D.re i x

def power (i : I) : ℝ := (∑ x ∈ C, D.re i x)^2 + (∑ x ∈ C, D.im i x)^2

def admissible : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → kernel D (x-y) ≤ 0

theorem kernel_at_zero : kernel D 0 = D.mean + ∑ i, D.weight i := by
  simp [kernel,D.re_zero]

theorem kernel_pos : 0 < kernel D 0 := by
  rw [kernel_at_zero]
  exact add_pos_of_pos_of_nonneg D.mean_pos (Finset.sum_nonneg (fun i _ => D.weight_nn i))

omit [Fintype I] in
theorem power_nonneg (i : I) : 0 ≤ power D C i :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [Fintype I] in
theorem power_zero_iff (i : I) : power D C i = 0 ↔
    (∑ x ∈ C, D.re i x) = 0 ∧ (∑ x ∈ C, D.im i x) = 0 := by
  unfold power
  constructor
  · intro h
    have hr := sq_nonneg (∑ x ∈ C, D.re i x)
    have hi := sq_nonneg (∑ x ∈ C, D.im i x)
    exact ⟨sq_eq_zero_iff.mp (by linarith),sq_eq_zero_iff.mp (by linarith)⟩
  · rintro ⟨a,b⟩
    rw [a,b]
    norm_num

omit [Fintype I] in
private theorem single_mode (i : I) :
    (∑ x ∈ C, ∑ y ∈ C, D.re i (x-y)) = power D C i := by
  simp only [D.subtract, Finset.sum_add_distrib, power, sq, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem energy :
    (∑ x ∈ C, ∑ y ∈ C, kernel D (x-y)) =
      D.mean * (C.card:ℝ)^2 + ∑ i, D.weight i * power D C i := by
  have swap (x : G) :
      (∑ y ∈ C, ∑ i, D.weight i * D.re i (x-y)) =
      ∑ i, ∑ y ∈ C, D.weight i * D.re i (x-y) := Finset.sum_comm
  simp only [kernel,Finset.sum_add_distrib,swap,Finset.sum_const,nsmul_eq_mul]
  congr 1
  · ring
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,single_mode]

open Classical in
def pairLoss (x y : G) : ℝ := if x = y then 0 else -kernel D (x-y)

theorem slack :
    (C.card:ℝ) * (kernel D 0 - D.mean * C.card) =
      (∑ x ∈ C, ∑ y ∈ C, pairLoss D x y) + ∑ i, D.weight i * power D C i := by
  classical
  have diag : (∑ x ∈ C, ∑ y ∈ C, kernel D (x-y)) +
      (∑ x ∈ C, ∑ y ∈ C, pairLoss D x y) = C.card * kernel D 0 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ C, kernel D 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.sum_add_distrib,Finset.sum_eq_single_of_mem x hx]
        · simp [pairLoss]
        · intro y _ hy
          simp [pairLoss,Ne.symm hy]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [energy] at diag
  linarith

theorem pairLoss_nn (h : admissible D C) {x y : G} (hx : x ∈ C) (hy : y ∈ C) :
    0 ≤ pairLoss D x y := by
  unfold pairLoss
  split
  · exact le_rfl
  · exact neg_nonneg.mpr (h x hx y hy (by assumption))

theorem bound (h : admissible D C) : D.mean * C.card ≤ kernel D 0 := by
  have e := slack D C
  have a : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, pairLoss D x y :=
    Finset.sum_nonneg fun _ hx => Finset.sum_nonneg fun _ hy => pairLoss_nn D C h hx hy
  have b : 0 ≤ ∑ i, D.weight i * power D C i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (D.weight_nn i) (power_nonneg D C i)
  by_cases h0 : C.card = 0
  · rw [h0, Nat.cast_zero, mul_zero]
    exact (kernel_pos D).le
  have hc : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  by_contra! ht
  have bad := mul_neg_of_pos_of_neg hc (sub_neg.mpr ht)
  rw [e] at bad
  exact (not_lt_of_ge (add_nonneg a b)) bad

/-- An attained bound forces all code differences off the diagonal to be
zeros of the kernel. Every strictly weighted mode also sums to zero. -/
theorem equality_iff (h : admissible D C) (hne : C.Nonempty) :
    D.mean * C.card = kernel D 0 ↔
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → kernel D (x-y) = 0) ∧
    ∀ i, 0 < D.weight i → (∑ x ∈ C, D.re i x) = 0 ∧ (∑ x ∈ C, D.im i x) = 0 := by
  have e := slack D C
  have a (x) (hx : x ∈ C) : 0 ≤ ∑ y ∈ C, pairLoss D x y :=
    Finset.sum_nonneg fun _ hy => pairLoss_nn D C h hx hy
  have b (i) (_ : i ∈ Finset.univ) : 0 ≤ D.weight i * power D C i :=
    mul_nonneg (D.weight_nn i) (power_nonneg D C i)
  constructor
  · intro ht
    rw [ht,sub_self,mul_zero] at e
    have t := Finset.sum_nonneg a
    have u := Finset.sum_nonneg b
    constructor
    · intro x hx y hy ne
      have s := (Finset.sum_eq_zero_iff_of_nonneg a).mp (by linarith) x hx
      have w := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ hz => pairLoss_nn D C h hx hz)).mp s y hy
      simpa [pairLoss,ne] using w
    · intro i hi
      have z := (Finset.sum_eq_zero_iff_of_nonneg b).mp (by linarith) i (Finset.mem_univ _)
      exact (power_zero_iff D C i).mp ((mul_eq_zero.mp z).resolve_left hi.ne')
  · rintro ⟨hp,hw⟩
    have za : (∑ x ∈ C, ∑ y ∈ C, pairLoss D x y) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      by_cases ne : x = y
      · simp [pairLoss,ne]
      · simp [pairLoss,ne,hp x hx y hy ne]
    have zb : (∑ i, D.weight i * power D C i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases eq_or_lt_of_le (D.weight_nn i) with eq|lt
      · rw [← eq,zero_mul]
      · rw [(power_zero_iff D C i).mpr (hw i lt),mul_zero]
    rw [za,zb,add_zero] at e
    have hc : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc.ne')).symm

/-- The upper bound in quotient form. -/
theorem cardinal_le (h : admissible D C) : (C.card:ℝ) ≤ kernel D 0 / D.mean := by
  rw [le_div_iff₀ D.mean_pos,mul_comm]
  exact bound D C h

namespace Binary

abbrev Word (n : ℕ) := Fin n → ZMod 2

variable {n d : ℕ}

def hamming (x y : Word n) : ℕ := ∑ i, if x i = y i then 0 else 1

def Separated (d : ℕ) (s : Finset (Word n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ hamming x y

def walsh (v : ZMod 2) : ℝ := if v = 0 then 1 else -1

private theorem walsh_sub (x y : ZMod 2) : walsh (x-y) = walsh x * walsh y := by
  have bits : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases bits x with rfl|rfl <;> rcases bits y with rfl|rfl <;>
    norm_num [walsh]

def plotkinData (hd : n < 2*d) : Data (Word n) (Fin n) where
  mean := 2*(d:ℝ)-n
  mean_pos := sub_pos.mpr (by exact_mod_cast hd)
  weight _ := 1
  weight_nn _ := zero_le_one
  re i x := walsh (x i)
  im _ _ := 0
  re_zero _ := by simp [walsh]
  subtract i x y := by rw [Pi.sub_apply,walsh_sub,zero_mul,add_zero]

private theorem sum_walsh (x y : Word n) :
    (∑ i, walsh ((x-y) i)) = (n:ℝ) - 2*hamming x y := by
  have one (i : Fin n) : walsh (x i - y i) =
      1 - 2 * ((if x i = y i then 0 else 1 : ℕ) : ℝ) := by
    by_cases h : x i = y i
    · simp [walsh,h]
    · norm_num [walsh,sub_eq_zero,h]
  simp only [Pi.sub_apply,one,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum,← Nat.cast_sum,hamming]

theorem walsh_kernel (hd : n < 2*d) (x y : Word n) :
    kernel (plotkinData hd) (x-y) = 2*(d:ℝ) - 2*hamming x y := by
  simp only [kernel,plotkinData,one_mul,sum_walsh]
  ring

theorem walsh_zero (hd : n < 2*d) : kernel (plotkinData hd) 0 = 2*(d:ℝ) := by
  rw [kernel_at_zero]
  simp [plotkinData]

private theorem good (hd : n < 2*d) {s : Finset (Word n)} (h : Separated d s) :
    admissible (plotkinData hd) s := by
  intro x hx y hy ne
  rw [walsh_kernel]
  have t : (d:ℝ) ≤ hamming x y := Nat.cast_le.mpr (h x hx y hy ne)
  linarith

theorem plotkin (hd : n < 2*d) {s : Finset (Word n)} (h : Separated d s) :
    (2*(d:ℝ) - n) * s.card ≤ 2*(d:ℝ) := by
  have e := bound _ _ (good hd h)
  rw [walsh_zero] at e
  exact e

theorem balanced (s : Finset (Word n)) (i : Fin n) :
    (∑ x ∈ s, walsh (x i)) = 0 ↔ 2 * (s.filter fun x => x i = 0).card = s.card := by
  have e : (∑ x ∈ s, walsh (x i)) + s.card =
      2 * ((s.filter fun x => x i = 0).card : ℝ) := by
    calc
      _ = ∑ x ∈ s, (walsh (x i) + 1) := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
      _ = ∑ _x ∈ s.filter (fun x => x i = 0), (2:ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        unfold walsh
        split <;> norm_num
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  constructor
  · intro h
    have t : 2 * ((s.filter fun x => x i = 0).card : ℝ) = s.card := by linarith
    exact_mod_cast t
  · intro h
    have t : 2 * ((s.filter fun x => x i = 0).card : ℝ) = s.card := by exact_mod_cast h
    linarith

theorem plotkin_equality (hd : n < 2*d) {s : Finset (Word n)}
    (h : Separated d s) (hn : s.Nonempty) :
    (2*(d:ℝ) - n) * s.card = 2*(d:ℝ) ↔
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → hamming x y = d) ∧
    ∀ i, 2 * (s.filter fun x => x i = 0).card = s.card := by
  have he (x y : Word n) :
      kernel (plotkinData hd) (x-y) = 0 ↔ hamming x y = d := by
    rw [walsh_kernel,sub_eq_zero, mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),
      Nat.cast_inj,eq_comm]
  have e := equality_iff _ _ (good hd h) hn
  rw [walsh_zero] at e
  simp only [he] at e
  simpa [plotkinData,balanced] using e

/-- Eight length-seven binary words obtained by evaluating the linear
forms in three bits at the seven nonzero inputs. -/
def simplex7 : Finset (Word 7) :=
  {![0,0,0,0,0,0,0], ![0,0,0,1,1,1,1], ![0,1,1,0,0,1,1], ![0,1,1,1,1,0,0],
   ![1,0,1,0,1,0,1], ![1,0,1,1,0,1,0], ![1,1,0,0,1,1,0], ![1,1,0,1,0,0,1]}

theorem simplex7_code : simplex7.card = 8 ∧ Separated 4 simplex7 := by
  unfold Separated
  decide +kernel

theorem simplex7_optimal (s : Finset (Word 7)) (h : Separated 4 s) :
    s.card ≤ simplex7.card := by
  have t := plotkin (by decide : 7 < 2*4) h
  norm_num at t
  rw [simplex7_code.1]
  exact t

/-- Degree two also handles minimum distance exactly half the length.
The diagonal products of Walsh signs contribute the constant term. -/
abbrev Modes (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

private def walsh2 (i : Modes n) (x : Word n) : ℝ :=
  Sum.elim (fun j => walsh (x j)) (fun t => walsh (x t.1) * walsh (x t.2)) i

private def weights2 (i : Modes n) : ℝ :=
  Sum.elim (fun _ => (n:ℝ)) (fun t => if t.1 = t.2 then 0 else 1) i

def quadraticData (hn : 0 < n) : Data (Word n) (Modes n) where
  mean := n
  mean_pos := Nat.cast_pos.mpr hn
  weight := weights2
  weight_nn i := by
    rcases i with j | ⟨j,k⟩
    · exact Nat.cast_nonneg _
    · change (0:ℝ) ≤ if j = k then 0 else 1
      split <;> norm_num
  re := walsh2
  im _ _ := 0
  re_zero i := by cases i <;> simp [walsh2,walsh]
  subtract i x y := by
    cases i <;> simp [walsh2,walsh_sub]
    ring

private theorem walsh_square (z : ZMod 2) : walsh z * walsh z = 1 := by
  unfold walsh
  split <;> norm_num

private theorem quadratic_sum (x : Word n) :
    (∑ i : Modes n, weights2 i * walsh2 i x) =
    n*(∑ i, walsh (x i)) + ((∑ i, walsh (x i))^2 - n) := by
  have e (j k : Fin n) :
      (if j = k then (0:ℝ) else 1) * (walsh (x j) * walsh (x k)) =
      walsh (x j) * walsh (x k) - (if j = k then 1 else 0) := by
    by_cases h : j = k
    · simp [h,walsh_square]
    · simp [h]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [weights2,walsh2,Sum.elim_inl,Sum.elim_inr,e,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum]
  rw [← Finset.sum_mul,sq]

theorem quadratic_kernel (hn : 0 < n) (x y : Word n) :
    kernel (quadraticData hn) (x-y) =
      ((n:ℝ) - 2*hamming x y) * (2*n - 2*hamming x y) := by
  change (n:ℝ) + ∑ i, weights2 i * walsh2 i (x-y) = _
  rw [quadratic_sum,sum_walsh]
  ring

private theorem quadratic_zero (hn : 0 < n) :
    kernel (quadraticData hn) 0 = 2*(n:ℝ)^2 := by
  have e := quadratic_kernel hn 0 0
  simp only [sub_zero,hamming,↓reduceIte,Finset.sum_const_zero,
    Nat.cast_zero,mul_zero] at e
  rw [e]
  ring

theorem hamming_le (x y : Word n) : hamming x y ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, 1 := by
      unfold hamming
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    _ = n := by simp

private theorem good_quadratic (hn : 0 < n) (hd : n ≤ 2*d) {s : Finset (Word n)}
    (h : Separated d s) : admissible (quadraticData hn) s := by
  intro x hx y hy ne
  rw [quadratic_kernel]
  have h₁ : (n:ℝ) ≤ 2*d := by exact_mod_cast hd
  have h₂ : (d:ℝ) ≤ hamming x y := Nat.cast_le.mpr (h x hx y hy ne)
  have h₃ : (hamming x y:ℝ) ≤ n := Nat.cast_le.mpr (hamming_le x y)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem orthoplex (hn : 0 < n) (hd : n ≤ 2*d) {s : Finset (Word n)}
    (h : Separated d s) : s.card ≤ 2*n := by
  have a := bound _ _ (good_quadratic hn hd h)
  rw [quadratic_zero] at a
  change (n:ℝ) * s.card ≤ 2*(n:ℝ)^2 at a
  have t : (s.card:ℝ) ≤ 2*n := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    linarith
  exact_mod_cast t

/-- A code meeting the orthoplex bound has only half-length and full-length
distances between distinct words. Each sign column is balanced, and
distinct sign columns are orthogonal. -/
theorem orthoplex_equality (hn : 0 < n) (hd : n ≤ 2*d) {s : Finset (Word n)}
    (h : Separated d s) (ht : s.card = 2*n) :
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → n = 2*hamming x y ∨ n = hamming x y) ∧
    (∀ i, 2 * (s.filter fun x => x i = 0).card = s.card) ∧
    ∀ i j, i ≠ j → (∑ x ∈ s, walsh (x i) * walsh (x j)) = 0 := by
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have eq := (equality_iff _ _ (good_quadratic hn hd h) ne).mp
  have e : (quadraticData hn).mean * s.card = kernel (quadraticData hn) 0 := by
    rw [quadratic_zero,ht]
    simp only [quadraticData,Nat.cast_mul,Nat.cast_ofNat]
    ring
  obtain ⟨hp,hf⟩ := eq e
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    have he := hp x hx y hy hxy
    rw [quadratic_kernel,mul_eq_zero,sub_eq_zero,sub_eq_zero,
      mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)] at he
    exact_mod_cast he
  · intro i
    apply (balanced s i).mp
    exact (hf (.inl i) (Nat.cast_pos.mpr hn)).1
  · intro i j hij
    exact (hf (.inr (i,j)) (by simp [quadraticData,weights2,hij])).1

/-- All affine binary functions on three bits, evaluated at all eight inputs. -/
def extended8 : Finset (Word 8) :=
  {![0,0,0,0,0,0,0,0], ![0,1,0,1,0,1,0,1],
   ![0,0,1,1,0,0,1,1], ![0,1,1,0,0,1,1,0],
   ![0,0,0,0,1,1,1,1], ![0,1,0,1,1,0,1,0],
   ![0,0,1,1,1,1,0,0], ![0,1,1,0,1,0,0,1],
   ![1,1,1,1,1,1,1,1], ![1,0,1,0,1,0,1,0],
   ![1,1,0,0,1,1,0,0], ![1,0,0,1,1,0,0,1],
   ![1,1,1,1,0,0,0,0], ![1,0,1,0,0,1,0,1],
   ![1,1,0,0,0,0,1,1], ![1,0,0,1,0,1,1,0]}

set_option maxHeartbeats 1500000 in
theorem extended8_code : extended8.card = 16 ∧ Separated 4 extended8 := by
  unfold Separated
  decide +kernel

theorem extended8_optimal (s : Finset (Word 8)) (h : Separated 4 s) :
    s.card ≤ extended8.card := by
  rw [extended8_code.1]
  exact orthoplex (by decide) (by decide) h

end Binary
end
end Synergetics.FourierPacking
