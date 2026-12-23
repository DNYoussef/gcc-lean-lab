import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Finite Fourier bounds for separated point sets

The finite expansion has a strictly positive constant term and nonnegative mode weights.
If its kernel is nonpositive on differences of distinct codewords, we obtain a size bound.
We identify both contributions to the gap, recover the binary Plotkin and orthoplex bounds,
and verify sharp examples in lengths seven and eight.

Sum the kernel over ordered pairs of words. Count by frequencies and
each mode contributes a squared length. Count by pairs and the diagonal
is an upper bound. This is the argument in [MatolcsiWeiner2014],
Theorem 2.1, pp. 2-3. Here `slack` keeps both remainders. The expansion
is given explicitly, so the ambient group needn't be finite.

A bit becomes a sign. Each difference in a coordinate subtracts two
from the dot product. The linear kernel gives `plotkin` above half
the block length, as in [GuerriniEtAl2016], Theorem 4, p. 2, with
two symbols. [Plotkin1960], pp. 446-448, counts disagreements by column,
distinguishes odd from even sizes and gives the two example sizes below.
Here the equality test concerns the inequality before any rounding.
At half the length its constant part would vanish.
The quadratic kernel restores a positive constant when the length
is positive.

Normalize each sign row to length one. The rows then meet at angles
of at least a right angle when the distance is at least half the length.
For dimensions at least two [Rankin1955], Theorem 1(iv), pp. 139 and
142, gives the same size bound by projection. Here `orthoplex_equality`
also reads column conditions from the vanishing remainders.
Compare the two finite examples with the simplex and Hadamard families
in [CohnZhao2014], Table I, p. 3. Optimality here concerns size for a
given length and minimum distance.

References
[MatolcsiWeiner2014] M. Matolcsi and M. Weiner.
An improvement on the Delsarte-type LP-bound with application to MUBs.
Preprint, 2014. arxiv:1409.7194

[GuerriniEtAl2016] Eleonora Guerrini, Alessio Meneghetti and Massimiliano Sala.
On optimal nonlinear systematic codes.
Preprint, version 3, 2016. arxiv:1506.03227

[CohnZhao2014] Henry Cohn and Yufei Zhao.
Energy-minimizing error-correcting codes.
Preprint, version 2, 2014. arxiv:1212.1913

[Rankin1955] R. A. Rankin.
The closest packing of spherical caps in n dimensions.
Proceedings of the Glasgow Mathematical Association 2, 139-144, 1955.
doi:10.1017/S2040618500033219

[Plotkin1960] M. Plotkin.
Binary codes with specified minimum distance.
IRE Transactions on Information Theory 6, 445-450, 1960. doi:10.1109/tit.1960.1057584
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
  -- The cosine subtraction formula gives precisely the required real-part identity.
  subtract i x y := by rw [map_sub,Real.cos_sub]

variable (D : Data G I) (C : Finset G)

/-- Add the weighted real modes to a strictly positive constant. -/
def kernel (x : G) : ℝ := D.mean + ∑ i, D.weight i * D.re i x

/-- Square the length of the sum of all mode vectors over the code. -/
def power (i : I) : ℝ := (∑ x ∈ C, D.re i x)^2 + (∑ x ∈ C, D.im i x)^2

/-- Test the sign of the kernel only at differences of distinct codewords. -/
def admissible : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → kernel D (x-y) ≤ 0

/-- Every real mode equals one at zero, giving the contribution of an identical pair. -/
theorem kernel_at_zero : kernel D 0 = D.mean + ∑ i, D.weight i := by
  simp [kernel,D.re_zero]

/-- The positive constant survives because no weight is negative. -/
theorem kernel_pos : 0 < kernel D 0 := by
  rw [kernel_at_zero]
  exact add_pos_of_pos_of_nonneg D.mean_pos (Finset.sum_nonneg (fun i _ => D.weight_nn i))

omit [Fintype I] in
/-- Both real squares are nonnegative, independently of the kernel sign. -/
theorem power_nonneg (i : I) : 0 ≤ power D C i :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [Fintype I] in
/-- A mode cancels exactly when both its real and imaginary sums vanish. -/
theorem power_zero_iff (i : I) : power D C i = 0 ↔
    (∑ x ∈ C, D.re i x) = 0 ∧ (∑ x ∈ C, D.im i x) = 0 := by
  unfold power
  constructor
  · intro h
    -- Neither square can offset a positive value of the other.
    have hr := sq_nonneg (∑ x ∈ C, D.re i x)
    have hi := sq_nonneg (∑ x ∈ C, D.im i x)
    exact ⟨sq_eq_zero_iff.mp (by linarith),sq_eq_zero_iff.mp (by linarith)⟩
  -- For the reverse implication substitute the two zero sums.
  · rintro ⟨a,b⟩
    rw [a,b]
    norm_num

omit [Fintype I] in
/-- The subtraction identity separates each pair into two products, yielding two squares of sums. -/
private theorem single_mode (i : I) :
    (∑ x ∈ C, ∑ y ∈ C, D.re i (x-y)) = power D C i := by
  simp only [D.subtract, Finset.sum_add_distrib, power, sq, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- Sum by mode to express the pair total as the constant contribution plus weighted powers. -/
theorem energy :
    (∑ x ∈ C, ∑ y ∈ C, kernel D (x-y)) =
      D.mean * (C.card:ℝ)^2 + ∑ i, D.weight i * power D C i := by
  -- All sums are finite. Move the frequency sum outside the second word sum.
  have swap (x : G) :
      (∑ y ∈ C, ∑ i, D.weight i * D.re i (x-y)) =
      ∑ i, ∑ y ∈ C, D.weight i * D.re i (x-y) := Finset.sum_comm
  -- The constant occurs once for each ordered pair, including equal words.
  simp only [kernel,Finset.sum_add_distrib,swap,Finset.sum_const,nsmul_eq_mul]
  congr 1
  · ring
  -- Collect both word sums for each mode and use their squared lengths.
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,single_mode]

open Classical in
/-- On distinct words this is the cost of replacing a nonpositive kernel value by zero. -/
def pairLoss (x y : G) : ℝ := if x = y then 0 else -kernel D (x-y)

/-- The gap times the code size equals the two discarded sums, even before imposing their signs. -/
theorem slack :
    (C.card:ℝ) * (kernel D 0 - D.mean * C.card) =
      (∑ x ∈ C, ∑ y ∈ C, pairLoss D x y) + ∑ i, D.weight i * power D C i := by
  classical
  -- Adding back each pair loss cancels every entry off the diagonal.
  have diag : (∑ x ∈ C, ∑ y ∈ C, kernel D (x-y)) +
      (∑ x ∈ C, ∑ y ∈ C, pairLoss D x y) = C.card * kernel D 0 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ C, kernel D 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        -- In a row indexed by x, only the column indexed by x remains.
        rw [← Finset.sum_add_distrib,Finset.sum_eq_single_of_mem x hx]
        · simp [pairLoss]
        · intro y _ hy
          simp [pairLoss,Ne.symm hy]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  -- Replace the original total by the expansion in modes and collect the constant terms.
  rw [energy] at diag
  linarith

/-- The diagonal costs nothing and admissibility gives the sign elsewhere. -/
theorem pairLoss_nn (h : admissible D C) {x y : G} (hx : x ∈ C) (hy : y ∈ C) :
    0 ≤ pairLoss D x y := by
  unfold pairLoss
  -- Split off the diagonal before applying the hypothesis on distinct words.
  split
  · exact le_rfl
  · exact neg_nonneg.mpr (h x hx y hy (by assumption))

/-- The positive constant times the code size cannot exceed the diagonal kernel value. -/
theorem bound (h : admissible D C) : D.mean * C.card ≤ kernel D 0 := by
  have e := slack D C
  -- The first remainder is nonnegative by admissibility, the second by the signs of weights and
  -- powers.
  have a : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, pairLoss D x y :=
    Finset.sum_nonneg fun _ hx => Finset.sum_nonneg fun _ hy => pairLoss_nn D C h hx hy
  have b : 0 ≤ ∑ i, D.weight i * power D C i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (D.weight_nn i) (power_nonneg D C i)
  -- The empty code needs no division. Otherwise the size is strictly positive.
  by_cases h0 : C.card = 0
  · rw [h0, Nat.cast_zero, mul_zero]
    exact (kernel_pos D).le
  have hc : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  -- Violating the bound would make the sum of the two remainders negative.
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
  -- Keep nonnegativity at the level of a row and a single mode, so equality can be tested termwise.
  have e := slack D C
  have a (x) (hx : x ∈ C) : 0 ≤ ∑ y ∈ C, pairLoss D x y :=
    Finset.sum_nonneg fun _ hy => pairLoss_nn D C h hx hy
  have b (i) (_ : i ∈ Finset.univ) : 0 ≤ D.weight i * power D C i :=
    mul_nonneg (D.weight_nn i) (power_nonneg D C i)
  constructor
  · intro ht
    -- Attainment forces both sums to vanish, since neither can be negative.
    rw [ht,sub_self,mul_zero] at e
    have t := Finset.sum_nonneg a
    have u := Finset.sum_nonneg b
    constructor
    · intro x hx y hy ne
      -- First isolate a row of zero cost and then one entry of that row.
      have s := (Finset.sum_eq_zero_iff_of_nonneg a).mp (by linarith) x hx
      have w := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ hz => pairLoss_nn D C h hx hz)).mp s y hy
      simpa [pairLoss,ne] using w
    · intro i hi
      -- At positive weight the power itself must vanish, forcing both mode sums to be zero.
      have z := (Finset.sum_eq_zero_iff_of_nonneg b).mp (by linarith) i (Finset.mem_univ _)
      exact (power_zero_iff D C i).mp ((mul_eq_zero.mp z).resolve_left hi.ne')
  · rintro ⟨hp,hw⟩
    -- Conversely every diagonal cost is zero by definition and each other cost vanishes by hypothesis.
    have za : (∑ x ∈ C, ∑ y ∈ C, pairLoss D x y) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      by_cases ne : x = y
      · simp [pairLoss,ne]
      · simp [pairLoss,ne,hp x hx y hy ne]
    -- A mode either has zero weight or has zero power. No cancellation between modes is needed.
    have zb : (∑ i, D.weight i * power D C i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases eq_or_lt_of_le (D.weight_nn i) with eq|lt
      · rw [← eq,zero_mul]
      · rw [(power_zero_iff D C i).mpr (hw i lt),mul_zero]
    -- Only here do we need a word, to cancel the size from the gap identity.
    rw [za,zb,add_zero] at e
    have hc : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hc.ne')).symm

/-- The upper bound in quotient form. -/
theorem cardinal_le (h : admissible D C) : (C.card:ℝ) ≤ kernel D 0 / D.mean := by
  rw [le_div_iff₀ D.mean_pos,mul_comm]
  exact bound D C h

namespace Binary

/-- A binary word has one bit in each of n labeled positions. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

variable {n d : ℕ}

/-- Count the positions on which the two words disagree. -/
def hamming (x y : Word n) : ℕ := ∑ i, if x i = y i then 0 else 1

/-- Distinct words must differ in at least the specified number of positions. -/
def Separated (d : ℕ) (s : Finset (Word n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ hamming x y

/-- Encode zero by a positive sign and one by a negative sign. -/
def walsh (v : ZMod 2) : ℝ := if v = 0 then 1 else -1

/-- Checking four bit pairs shows that subtraction of bits becomes multiplication of signs. -/
private theorem walsh_sub (x y : ZMod 2) : walsh (x-y) = walsh x * walsh y := by
  have bits : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases bits x with rfl|rfl <;> rcases bits y with rfl|rfl <;>
    norm_num [walsh]

/-- One mode per coordinate suffices when twice the distance exceeds the length. -/
def plotkinData (hd : n < 2*d) : Data (Word n) (Fin n) where
  mean := 2*(d:ℝ)-n
  mean_pos := sub_pos.mpr (by exact_mod_cast hd)
  weight _ := 1
  weight_nn _ := zero_le_one
  re i x := walsh (x i)
  im _ _ := 0
  re_zero _ := by simp [walsh]
  -- Multiplication of signs accounts for subtraction. The imaginary components vanish.
  subtract i x y := by rw [Pi.sub_apply,walsh_sub,zero_mul,add_zero]

/-- Each disagreement replaces a positive sign by a negative one, lowering the sum by two. -/
private theorem sum_walsh (x y : Word n) :
    (∑ i, walsh ((x-y) i)) = (n:ℝ) - 2*hamming x y := by
  -- Check agreement and disagreement at one position.
  have one (i : Fin n) : walsh (x i - y i) =
      1 - 2 * ((if x i = y i then 0 else 1 : ℕ) : ℝ) := by
    by_cases h : x i = y i
    · simp [walsh,h]
    · norm_num [walsh,sub_eq_zero,h]
  -- Summing the indicator counts disagreements. The constant terms sum to the length.
  simp only [Pi.sub_apply,one,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum,← Nat.cast_sum,hamming]

/-- The length term cancels, leaving twice the difference between required and actual distance. -/
theorem walsh_kernel (hd : n < 2*d) (x y : Word n) :
    kernel (plotkinData hd) (x-y) = 2*(d:ℝ) - 2*hamming x y := by
  simp only [kernel,plotkinData,one_mul,sum_walsh]
  ring

/-- At zero the linear kernel has value twice the distance parameter. -/
theorem walsh_zero (hd : n < 2*d) : kernel (plotkinData hd) 0 = 2*(d:ℝ) := by
  rw [kernel_at_zero]
  simp [plotkinData]

/-- The distance hypothesis gives the sign on every distinct pair. -/
private theorem good (hd : n < 2*d) {s : Finset (Word n)} (h : Separated d s) :
    admissible (plotkinData hd) s := by
  -- In the linear formula the actual distance is at least the required one.
  intro x hx y hy ne
  rw [walsh_kernel]
  have t : (d:ℝ) ≤ hamming x y := Nat.cast_le.mpr (h x hx y hy ne)
  linarith

/-- For a binary code above half the length, the linear kernel gives the Plotkin size bound. -/
theorem plotkin (hd : n < 2*d) {s : Finset (Word n)} (h : Separated d s) :
    (2*(d:ℝ) - n) * s.card ≤ 2*(d:ℝ) := by
  have e := bound _ _ (good hd h)
  rw [walsh_zero] at e
  exact e

/-- A column has zero sign sum exactly when half its entries are zero bits. -/
theorem balanced (s : Finset (Word n)) (i : Fin n) :
    (∑ x ∈ s, walsh (x i)) = 0 ↔ 2 * (s.filter fun x => x i = 0).card = s.card := by
  -- Add one per word. The new summand is two on zero bits and zero on one bits.
  have e : (∑ x ∈ s, walsh (x i)) + s.card =
      2 * ((s.filter fun x => x i = 0).card : ℝ) := by
    calc
      _ = ∑ x ∈ s, (walsh (x i) + 1) := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
      -- Restrict the sum to the zero bits and count them with multiplicity two.
      _ = ∑ _x ∈ s.filter (fun x => x i = 0), (2:ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        unfold walsh
        split <;> norm_num
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  -- The resulting identity turns the real sign sum condition into integer equality in both directions.
  constructor
  · intro h
    have t : 2 * ((s.filter fun x => x i = 0).card : ℝ) = s.card := by linarith
    exact_mod_cast t
  · intro h
    have t : 2 * ((s.filter fun x => x i = 0).card : ℝ) = s.card := by exact_mod_cast h
    linarith

/-- A nonempty separated code attains the linear bound exactly at constant distance with balanced
columns. -/
theorem plotkin_equality (hd : n < 2*d) {s : Finset (Word n)}
    (h : Separated d s) (hn : s.Nonempty) :
    (2*(d:ℝ) - n) * s.card = 2*(d:ℝ) ↔
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → hamming x y = d) ∧
    ∀ i, 2 * (s.filter fun x => x i = 0).card = s.card := by
  -- A zero of this kernel means the distance is exactly the threshold.
  have he (x y : Word n) :
      kernel (plotkinData hd) (x-y) = 0 ↔ hamming x y = d := by
    rw [walsh_kernel,sub_eq_zero, mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),
      Nat.cast_inj,eq_comm]
  -- All coordinate weights are one. Vanishing powers therefore test every column.
  have e := equality_iff _ _ (good hd h) hn
  rw [walsh_zero] at e
  simp only [he] at e
  simpa [plotkinData,balanced] using e

/-- Eight length-seven binary words obtained by evaluating the linear
forms in three bits at the seven nonzero inputs. -/
def simplex7 : Finset (Word 7) :=
  {![0,0,0,0,0,0,0], ![0,0,0,1,1,1,1], ![0,1,1,0,0,1,1], ![0,1,1,1,1,0,0],
   ![1,0,1,0,1,0,1], ![1,0,1,1,0,1,0], ![1,1,0,0,1,1,0], ![1,1,0,1,0,0,1]}

/-- Finite evaluation verifies eight different words and the lower bound of four on pairwise distances.
-/
theorem simplex7_code : simplex7.card = 8 ∧ Separated 4 simplex7 := by
  unfold Separated
  decide +kernel

/-- At length seven and distance at least four the linear bound allows only eight words. -/
theorem simplex7_optimal (s : Finset (Word 7)) (h : Separated 4 s) :
    s.card ≤ simplex7.card := by
  -- Twice the required distance exceeds the length by one, so the bound reduces to eight.
  have t := plotkin (by decide : 7 < 2*4) h
  norm_num at t
  rw [simplex7_code.1]
  exact t

/-- Degree two also handles minimum distance exactly half the length.
The diagonal products of Walsh signs contribute the constant term. -/
abbrev Modes (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

/-- Use single signs and all ordered products of two signs as modes. -/
private def walsh2 (i : Modes n) (x : Word n) : ℝ :=
  Sum.elim (fun j => walsh (x j)) (fun t => walsh (x t.1) * walsh (x t.2)) i

/-- Equal indices give constant products. Set their weights to zero and count them in the constant. -/
private def weights2 (i : Modes n) : ℝ :=
  Sum.elim (fun _ => (n:ℝ)) (fun t => if t.1 = t.2 then 0 else 1) i

/-- For positive length, put that length in both the constant and each single-sign weight. -/
def quadraticData (hn : 0 < n) : Data (Word n) (Modes n) where
  mean := n
  mean_pos := Nat.cast_pos.mpr hn
  weight := weights2
  weight_nn i := by
    -- Each weight is the length, zero or one.
    rcases i with j | ⟨j,k⟩
    · exact Nat.cast_nonneg _
    · change (0:ℝ) ≤ if j = k then 0 else 1
      split <;> norm_num
  re := walsh2
  im _ _ := 0
  re_zero i := by cases i <;> simp [walsh2,walsh]
  subtract i x y := by
    -- A product of two sign modes still turns subtraction into multiplication.
    cases i <;> simp [walsh2,walsh_sub]
    ring

/-- Both possible signs square to one. -/
private theorem walsh_square (z : ZMod 2) : walsh z * walsh z = 1 := by
  unfold walsh
  split <;> norm_num

/-- The ordered products give the square of the sign sum minus one per diagonal position. -/
private theorem quadratic_sum (x : Word n) :
    (∑ i : Modes n, weights2 i * walsh2 i x) =
    n*(∑ i, walsh (x i)) + ((∑ i, walsh (x i))^2 - n) := by
  -- Restore the missing diagonal products by subtracting one only when the two indices agree.
  have e (j k : Fin n) :
      (if j = k then (0:ℝ) else 1) * (walsh (x j) * walsh (x k)) =
      walsh (x j) * walsh (x k) - (if j = k then 1 else 0) := by
    by_cases h : j = k
    · simp [h,walsh_square]
    · simp [h]
  -- Split single modes from pair modes and factor the double sum into two copies of the same sum.
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [weights2,walsh2,Sum.elim_inl,Sum.elim_inr,e,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum]
  rw [← Finset.sum_mul,sq]

/-- The quadratic factors vanish at half the length and at the full length. -/
theorem quadratic_kernel (hn : 0 < n) (x y : Word n) :
    kernel (quadraticData hn) (x-y) =
      ((n:ℝ) - 2*hamming x y) * (2*n - 2*hamming x y) := by
  change (n:ℝ) + ∑ i, weights2 i * walsh2 i (x-y) = _
  -- Restore the constant and express the sign sum in terms of Hamming distance.
  rw [quadratic_sum,sum_walsh]
  ring

/-- At an identical pair the quadratic has value twice the squared length. -/
private theorem quadratic_zero (hn : 0 < n) :
    kernel (quadraticData hn) 0 = 2*(n:ℝ)^2 := by
  -- Evaluate both factors at distance zero.
  have e := quadratic_kernel hn 0 0
  simp only [sub_zero,hamming,↓reduceIte,Finset.sum_const_zero,
    Nat.cast_zero,mul_zero] at e
  rw [e]
  ring

/-- At most one disagreement can occur in each position. -/
theorem hamming_le (x y : Word n) : hamming x y ≤ n := by
  calc
    _ ≤ ∑ _ : Fin n, 1 := by
      -- Bound each indicator by one before summing.
      unfold hamming
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
    _ = n := by simp

/-- Beyond half the length, including equality, the two factors have opposite weak signs. -/
private theorem good_quadratic (hn : 0 < n) (hd : n ≤ 2*d) {s : Finset (Word n)}
    (h : Separated d s) : admissible (quadraticData hn) s := by
  intro x hx y hy ne
  -- The minimum distance makes the first factor nonpositive. The full length bounds the second below
  -- by zero.
  rw [quadratic_kernel]
  have h₁ : (n:ℝ) ≤ 2*d := by exact_mod_cast hd
  have h₂ : (d:ℝ) ≤ hamming x y := Nat.cast_le.mpr (h x hx y hy ne)
  have h₃ : (hamming x y:ℝ) ≤ n := Nat.cast_le.mpr (hamming_le x y)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- At positive length, distance at least half the length permits at most twice as many words as
positions. -/
theorem orthoplex (hn : 0 < n) (hd : n ≤ 2*d) {s : Finset (Word n)}
    (h : Separated d s) : s.card ≤ 2*n := by
  -- Apply the common bound with the quadratic kernel and evaluate its diagonal.
  have a := bound _ _ (good_quadratic hn hd h)
  rw [quadratic_zero] at a
  change (n:ℝ) * s.card ≤ 2*(n:ℝ)^2 at a
  -- Cancel the positive length before returning to a bound on natural numbers.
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
  -- A positive length and twice as many words ensure the code is nonempty.
  have ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have eq := (equality_iff _ _ (good_quadratic hn hd h) ne).mp
  -- Substitute the given size to verify equality in the kernel estimate.
  have e : (quadraticData hn).mean * s.card = kernel (quadraticData hn) 0 := by
    rw [quadratic_zero,ht]
    simp only [quadraticData,Nat.cast_mul,Nat.cast_ofNat]
    ring
  obtain ⟨hp,hf⟩ := eq e
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    -- A zero product leaves two possible distances, one for each factor.
    have he := hp x hx y hy hxy
    rw [quadratic_kernel,mul_eq_zero,sub_eq_zero,sub_eq_zero,
      mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)] at he
    exact_mod_cast he
  · intro i
    -- Single sign modes have positive weight, so each column is balanced.
    apply (balanced s i).mp
    exact (hf (.inl i) (Nat.cast_pos.mpr hn)).1
  · intro i j hij
    -- For different indices the product mode has weight one. Its sum is the column dot product.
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
/-- Finite evaluation checks sixteen distinct words and minimum separation at least four. -/
theorem extended8_code : extended8.card = 16 ∧ Separated 4 extended8 := by
  unfold Separated
  decide +kernel

/-- The half-length bound gives sixteen, the size of the displayed length-eight code. -/
theorem extended8_optimal (s : Finset (Word 8)) (h : Separated 4 s) :
    s.card ≤ extended8.card := by
  rw [extended8_code.1]
  exact orthoplex (by decide) (by decide) h

end Binary
end
end Synergetics.FourierPacking
