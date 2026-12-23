import GrossmanKatz
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Rota's finite operator calculus over the reals

The polynomial translation by `a` is Mathlib's `Polynomial.taylor a`.
A delta operator commutes with every translation and sends `X` to a
nonzero constant. All operator series are evaluated on polynomials,
where the expansions terminate.

What plays the role of powers when differentiation is replaced by
a forward difference? The falling factorials do. For any delta
operator the corresponding polynomials are built one at a time by
taking primitives with value zero at the origin. Their coefficients
in an expansion can be read off by repeated lowering.

[RotaEtAl1973], Theorem 1, recovers the binomial identity by applying
this coefficient rule to translates. We use that argument, and in
the converse check commutation with translation on the basis itself.
Theorem 2 there expands any shift-invariant operator by applying it
to a translate and setting the variable to zero. A degree bound
lets us do this with ordinary finite sums throughout. The final
transport uses the chosen input and output scales separately.

References
* [RotaEtAl1973] G.-C. Rota, D. Kahaner and A. Odlyzko, "On the foundations of combinatorial theory.
  VIII. Finite operator calculus", J. Math. Anal. Appl. 42, 1973, doi:10.1016/0022-247x(73)90172-8.
-/

noncomputable section
open Polynomial Finset Module
open scoped Polynomial Nat
namespace GK.Umbral

/-- Work with real-linear maps on the real polynomial ring. -/
abbrev Operator := Module.End ℝ ℝ[X]

/-- A shift-invariant operator gives the same answer whether the input or the output is translated. -/
def ShiftInvariant (T : Operator) : Prop := ∀ x : ℝ, ∀ p : ℝ[X], T (taylor x p) = taylor x (T p)

/-- The nonzero constant on X ensures that a shift-invariant operator lowers positive degree by exactly
    one. -/
structure IsDelta (Q : Operator) : Prop where
  shift : ShiftInvariant Q
  on_X : ∃ c : ℝ, c ≠ 0 ∧ Q X = C c

/-- Normalization and the defining lowering rule for a basic sequence. -/
structure IsBasic (Q : Operator) (P : ℕ → ℝ[X]) : Prop where
  zero : P 0 = 1
  at_zero : ∀ n : ℕ, (P (n+1)).eval 0 = 0
  lower : ∀ n : ℕ, Q (P (n+1)) = ((n+1 : ℕ) : ℝ) • P n

variable {T Q : Operator} {P : ℕ → ℝ[X]}

/-- Finite expansion of any translation-invariant operator in Hasse derivatives.
The k-th Hasse derivative is the ordinary k-th derivative divided by k!. -/
theorem ShiftInvariant.expansion (h : ShiftInvariant T) (p : ℝ[X]) :
    T p = ∑ k ∈ range (p.natDegree + 1), (T (X^k)).eval 0 • hasseDeriv k p := by
  -- Compare at a general real point. Polynomials over the reals are determined by their values.
  apply Polynomial.funext
  intro x
  -- Move that point to the origin by translating before applying the operator.
  have he : (T p).eval x = (T (taylor x p)).eval 0 := by
    rw [h, taylor_eval, zero_add]
  -- Expand the translate in monomials. Linearity isolates the response to each power.
  rw [he, (taylor x p).as_sum_range_C_mul_X_pow, natDegree_taylor, map_sum,
      eval_finset_sum, eval_finset_sum]
  apply sum_congr rfl
  intro k _
  -- The Taylor coefficient at the chosen center is the corresponding Hasse derivative there.
  rw [← smul_eq_C_mul, map_smul, eval_smul, eval_smul, taylor_coeff, smul_eq_mul,
    smul_eq_mul, mul_comm]

/-- Constants vanish because translating X adds a constant but translating its output changes nothing.
-/
theorem IsDelta.on_C (h : IsDelta Q) (x : ℝ) : Q (C x) = 0 := by
  obtain ⟨c, _, hc⟩ := h.on_X
  -- Compare both orders of translation on X and cancel the common constant.
  have he := h.shift x X
  rw [taylor_X, map_add, hc, taylor_C] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

/-- In particular the unit polynomial is annihilated, the stopping point for iteration. -/
theorem IsDelta.on_one (h : IsDelta Q) : Q 1 = 0 := by rw [← C_1, h.on_C]

/-- The highest possibly nonzero coefficient after applying a delta operator. -/
theorem IsDelta.top_coeff (h : IsDelta Q) (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n+1) :
    (Q p).coeff n = (Q X).eval 0 * ((n+1 : ℕ) : ℝ) * p.coeff (n+1) := by
  -- Only the order-one term of the expansion can contribute at degree n.
  rw [h.shift.expansion, finset_sum_coeff, sum_eq_single 1]
  · rw [coeff_smul, hasseDeriv_coeff, smul_eq_mul, pow_one, Nat.choose_one_right, mul_assoc]
  · intro k _ hk
    -- The order-zero multiplier vanishes. A higher order would need coefficients beyond degree n+1.
    by_cases hz : k = 0
    · simp [hz, h.on_one]
    rw [coeff_smul, hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+k by
      omega), mul_zero, smul_zero]
  -- If the sum does not reach order one, the input is constant and the requested term vanishes too.
  · intro hk
    rw [mem_range] at hk
    rw [coeff_smul, hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+1 by
      omega), mul_zero, smul_zero]

/-- Every nonconstant input loses exactly one degree. -/
theorem IsDelta.degree_drop (h : IsDelta Q) {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree = n+1) : (Q p).degree = n := by
  -- A positive degree rules out the zero input.
  have hn : p ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at hp
    omega
  -- Its leading coefficient therefore survives as a nonzero factor.
  have hl : p.coeff (n+1) ≠ 0 := by
    rw [← hp, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  -- Multiply by the nonzero image of X and the positive integer n+1.
  have hc : (Q p).coeff n ≠ 0 := by
    obtain ⟨a, ha, hq⟩ := h.on_X
    rw [h.top_coeff p n hp.le, hq, eval_C]
    exact mul_ne_zero (mul_ne_zero ha (by positivity)) hl
  -- For an index above n the same coefficient formula now reads from beyond the input degree.
  have hu : (Q p).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [h.top_coeff p k (by omega), coeff_eq_zero_of_natDegree_lt (show p.natDegree < k+1 by
      omega), mul_zero]
  -- A nonzero coefficient attaining this upper bound fixes the exact degree.
  have hne : Q p ≠ 0 := fun e => hc (by rw [e, coeff_zero])
  rw [degree_eq_natDegree hne, natDegree_eq_of_le_of_coeff_ne_zero hu hc]

/-- The kernel is exactly the constants, since an input of positive degree leaves a nonzero output. -/
theorem IsDelta.kernel (h : IsDelta Q) (p : ℝ[X]) :
    Q p = 0 ↔ p = C (p.eval 0) := by
  constructor
  · intro he
    -- Separate constant inputs, including zero, from those to which degree drop applies.
    cases hp : p.natDegree with
    | zero =>
      rw [← coeff_zero_eq_eval_zero]
      exact eq_C_of_natDegree_eq_zero hp
    | succ n =>
      -- A polynomial of degree n cannot be zero.
      have hh := h.degree_drop hp
      simp [he] at hh
  -- In reverse the result is the constant rule.
  · intro he
    exact (congrArg Q he).trans (h.on_C _)

/-- Two primitives with the same value at zero agree. Their difference lies in the constant kernel. -/
theorem IsDelta.ext (h : IsDelta Q) {p q : ℝ[X]}
    (hd : Q p = Q q) (h0 : p.eval 0 = q.eval 0) : p = q := by
  have he := (h.kernel (p-q)).mp (by rw [map_sub, hd, sub_self])
  rw [eval_sub, h0, sub_self, map_zero] at he
  exact sub_eq_zero.mp he

/-- The images of positive powers span the ring because they include a polynomial of each degree. -/
theorem IsDelta.surjective (h : IsDelta Q) : Function.Surjective Q := by
  -- Arrange these images by degree, starting at zero.
  let B : Polynomial.Sequence ℝ := ⟨fun n => Q (X^(n+1)), fun n =>
    h.degree_drop (natDegree_X_pow _)⟩
  -- Every nonzero leading coefficient is invertible over the reals, giving the spanning property.
  have hs := B.span (fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (B.ne_zero i)))
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hs]
  -- Each generator of that span comes with its preimage.
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact ⟨X^(k+1), rfl⟩

/-- Antidifferentiation for the chosen delta operator, fixed to vanish at zero. -/
theorem IsDelta.primitive_exists (h : IsDelta Q) (p : ℝ[X]) :
    ∃ q : ℝ[X], Q q = p ∧ q.eval 0 = 0 := by
  -- Choose any preimage. Subtract its value at zero without changing the image.
  obtain ⟨q, hq⟩ := h.surjective p
  refine ⟨q - C (q.eval 0), ?_, ?_⟩
  · rw [map_sub, hq, h.on_C, sub_zero]
  · rw [eval_sub, eval_C, sub_self]

/-- Starting at one, take normalized primitives of the preceding polynomial scaled by the next index. -/
def IsDelta.basic (h : IsDelta Q) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => Classical.choose (h.primitive_exists (((n+1 : ℕ) : ℝ) • h.basic n))

/-- The chosen primitives satisfy both normalization and lowering by construction. -/
theorem IsDelta.isBasic (h : IsDelta Q) : IsBasic Q h.basic := by
  constructor
  · rfl
  -- The endpoint condition comes from the choice of a primitive vanishing at zero.
  · intro n
    rw [IsDelta.basic]
    exact (Classical.choose_spec (h.primitive_exists _)).2
  -- Its image supplies the lowering law.
  · intro n
    rw [IsDelta.basic]
    exact (Classical.choose_spec (h.primitive_exists _)).1

/-- Every delta operator admits exactly one normalized basic sequence. -/
theorem IsDelta.existsUnique_basic (h : IsDelta Q) : ∃! P : ℕ → ℝ[X], IsBasic Q P := by
  -- Use the recursively chosen sequence as the candidate.
  refine ⟨h.basic, h.isBasic, ?_⟩
  intro P hP
  funext n
  -- Compare one index at a time, starting with one as the common constant polynomial.
  induction n with
  | zero => rw [hP.zero, h.isBasic.zero]
  | succ n ih =>
    -- At a successor, the previous equality fixes the image. Both values at zero vanish.
    apply h.ext
    · rw [hP.lower, h.isBasic.lower, ih]
    · rw [hP.at_zero, h.isBasic.at_zero]

/-- Degree normalization is a consequence of the lowering and endpoint equations. -/
theorem IsBasic.degree_eq (b : IsBasic Q P) (h : IsDelta Q) (n : ℕ) :
    (P n).degree = n := by
  -- Start from the degree of one and infer each next degree from its image.
  induction n with
  | zero => simp [b.zero]
  | succ n ih =>
    -- The preceding polynomial and the positive integer multiplier both stay nonzero.
    have hn : P n ≠ 0 := degree_ne_bot.mp (by rw [ih]; simp)
    have hn' : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hl : Q (P (n+1)) ≠ 0 := by rw [b.lower]; exact smul_ne_zero hn' hn
    -- Scaling leaves the preceding degree unchanged.
    have hd : (Q (P (n+1))).natDegree = n := by
      rw [b.lower, natDegree_smul _ hn']
      exact natDegree_eq_of_degree_eq_some ih
    -- A constant next term would have zero image. Otherwise degree drop forces exactly one higher
    -- degree.
    cases hp : (P (n+1)).natDegree with
    | zero =>
      exact False.elim (hl ((congrArg Q (eq_C_of_natDegree_eq_zero hp)).trans (h.on_C _)))
    | succ k =>
      have hk : n = k := hd.symm.trans (natDegree_eq_of_degree_eq_some (h.degree_drop hp))
      have hnz : P (n+1) ≠ 0 := fun e => hl (by rw [e, map_zero])
      rw [degree_eq_natDegree hnz, hp, hk]

/-- The basic sequence is a genuine basis of the whole real polynomial ring. -/
def IsBasic.basis (b : IsBasic Q P) (h : IsDelta Q) : Basis ℕ ℝ ℝ[X] :=
  let S : Polynomial.Sequence ℝ := ⟨P, b.degree_eq h⟩
  S.basis (fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i)))

/-- The basis vector at each index is the basic polynomial with that index. -/
@[simp] theorem IsBasic.basis_apply (b : IsBasic Q P) (h : IsDelta Q) (i : ℕ) :
    b.basis h i = P i := by
  simp [IsBasic.basis]

/-- Repeated lowering produces the falling factorial of the index, zero after the degree is exhausted.
-/
theorem IsBasic.iterate (b : IsBasic Q P) (h : IsDelta Q) (n k : ℕ) :
    (Q^k) (P n) = (n.descFactorial k : ℝ) • P (n-k) := by
  -- Count applications and allow the starting index to vary.
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    -- At index zero any positive number of applications kills the unit polynomial.
    cases n with
    | zero =>
      rw [b.zero, h.on_one, map_zero, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
        Nat.cast_zero, zero_smul]
    | succ n =>
      -- The initial lowering contributes the next factor in the falling factorial.
      rw [b.lower, map_smul, ih, smul_smul, Nat.succ_descFactorial_succ, Nat.cast_mul,
        Nat.succ_sub_succ_eq_sub]

/-- An operator power above the input degree vanishes on that input, so the expansion terminates. -/
theorem IsDelta.nilpotent_on (h : IsDelta Q) (p : ℝ[X]) (k : ℕ) (hk : p.natDegree < k) :
    (Q^k) p = 0 := by
  -- Zero applications cannot exceed any natural degree.
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    -- A constant dies immediately. Otherwise one application shortens the remaining degree by one.
    cases hp : p.natDegree with
    | zero =>
      rw [eq_C_of_natDegree_eq_zero hp, h.on_C, map_zero]
    | succ n =>
      exact ih _ (by rw [natDegree_eq_of_degree_eq_some (h.degree_drop hp)]; omega)

/-- The dual coordinate of index k is evaluation at zero of Q^k, divided by k!. -/
theorem IsBasic.coordinates (b : IsBasic Q P) (h : IsDelta Q) (p : ℝ[X]) (k : ℕ) :
    (b.basis h).repr p k = ((Q^k) p).eval 0 / (k ! : ℝ) := by
  -- Both proposed coordinate maps are linear. It suffices to test each basic polynomial.
  have he : (b.basis h).coord k = (k ! : ℝ)⁻¹ • ((leval 0).comp (Q^k)) := by
    apply (b.basis h).ext
    intro i
    rw [Basis.coord_apply, Basis.repr_self_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      leval_apply, b.basis_apply, b.iterate h, eval_smul, smul_eq_mul, smul_eq_mul]
    -- Below the chosen index the iterate vanishes. At equality its value at zero is the factorial.
    rcases lt_trichotomy i k with hi | hi | hi
    · rw [if_neg hi.ne, Nat.descFactorial_eq_zero_iff_lt.mpr hi]
      simp
    · subst i
      have hf := Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.factorial_ne_zero k)
      simp [Nat.descFactorial_self, b.zero, hf]
    -- Above the chosen index a positive-index basic polynomial remains, vanishing at zero.
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show i-k ≠ 0 by omega)
      rw [if_neg hi.ne', hn, b.at_zero, mul_zero, mul_zero]
  -- Apply the linear identity to the given polynomial.
  rw [← Basis.coord_apply, he, LinearMap.smul_apply, LinearMap.comp_apply, leval_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Finite Taylor reconstruction for any delta operator. -/
theorem IsBasic.reconstruct (b : IsBasic Q P) (h : IsDelta Q) (p : ℝ[X]) :
    p = ∑ k ∈ range (p.natDegree + 1), (((Q^k) p).eval 0 / (k ! : ℝ)) • P k := by
  let B := b.basis h
  -- No nonzero coordinate lies beyond the natural degree.
  have hs : (B.repr p).support ⊆ range (p.natDegree + 1) := by
    intro i hi
    rw [mem_range]
    by_contra hnot
    -- At such an index the iterated operator is already zero.
    have he : B.repr p i = 0 := by
      rw [show B = b.basis h by rfl, b.coordinates, h.nilpotent_on p i (by omega), eval_zero,
        zero_div]
    exact Finsupp.mem_support_iff.mp hi he
  -- Write the basis expansion on its actual support.
  calc
    p = ∑ k ∈ (B.repr p).support, (B.repr p k) • B k := (B.linearCombination_repr p).symm
    _ = ∑ k ∈ range (p.natDegree + 1), (B.repr p k) • B k := by
      -- Extending the sum to the full degree range adds only zero coefficients.
      apply sum_subset hs
      intro k _ hk
      rw [show B.repr p k = 0 from not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hk), zero_smul]
    _ = _ := by
      -- Substitute the evaluation formula for the coordinates.
      apply sum_congr rfl
      intro k _
      rw [show B = b.basis h by rfl, b.coordinates, b.basis_apply]

/-- A shift passes through any number of applications by passing through them one at a time. -/
theorem ShiftInvariant.pow (h : ShiftInvariant T) (k : ℕ) : ShiftInvariant (T^k) := by
  intro x p
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, h, Module.End.mul_apply]

/-- Translation around any center. -/
theorem IsBasic.translate (b : IsBasic Q P) (h : IsDelta Q) (p : ℝ[X]) (x : ℝ) :
    taylor x p = ∑ k ∈ range (p.natDegree + 1), (((Q^k) p).eval x / (k ! : ℝ)) • P k := by
  -- Reconstruct the translated polynomial, which has the same degree bound.
  rw [b.reconstruct h (taylor x p), natDegree_taylor]
  apply sum_congr rfl
  intro k _
  -- Each operator power commutes with translation, changing evaluation at zero to evaluation at x.
  rw [h.shift.pow k, taylor_eval, zero_add]

/-- Rota's first expansion theorem. Each operator power is applied to the input
polynomial before summing, so there is no analytic convergence assumption. -/
theorem IsBasic.first_expansion (b : IsBasic Q P) (h : IsDelta Q) (ht : ShiftInvariant T)
    (p : ℝ[X]) :
    T p = ∑ k ∈ range (p.natDegree + 1), ((T (P k)).eval 0 / (k ! : ℝ)) • (Q^k) p := by
  -- Test at every real point and move the evaluation to zero by translating the input.
  apply Polynomial.funext
  intro x
  have he : (T p).eval x = (T (taylor x p)).eval 0 := by rw [ht, taylor_eval, zero_add]
  -- Apply the operator termwise to the translated expansion.
  rw [he, b.translate h p x, map_sum, eval_finset_sum, eval_finset_sum]
  apply sum_congr rfl
  intro k _
  -- Both expressions multiply the same two scalar evaluations and divide by the same factorial.
  rw [map_smul, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Polynomial form of the binomial identity. -/
def Binomial (P : ℕ → ℝ[X]) : Prop :=
  ∀ n : ℕ, ∀ x : ℝ, taylor x (P n) =
    ∑ k ∈ range (n+1), ((n.choose k : ℝ) * (P (n-k)).eval x) • P k

/-- A basic sequence for a delta operator satisfies the binomial law because its iterates lower the
    index. -/
theorem IsBasic.binomial (b : IsBasic Q P) (h : IsDelta Q) : Binomial P := by
  intro n x
  -- Use translation on the basic polynomial itself, whose degree fixes the upper limit.
  rw [b.translate h (P n) x, natDegree_eq_of_degree_eq_some (b.degree_eq h n)]
  apply sum_congr rfl
  intro k _
  -- The falling factorial divided by the nonzero factorial is the binomial coefficient.
  have hf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [b.iterate h, eval_smul, smul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _ hf]

/-- Evaluating the translated polynomial identity at the other argument yields the two-variable sum. -/
theorem Binomial.eval_add (b : Binomial P) (n : ℕ) (x y : ℝ) :
    (P n).eval (x+y) =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * (P k).eval x * (P (n-k)).eval y := by
  -- Evaluate termwise. The remaining factors are scalars and may be reordered.
  rw [← taylor_eval, b, eval_finset_sum]
  apply sum_congr rfl
  intro k _
  rw [eval_smul, smul_eq_mul]
  ring


section Converse

/-- A sequence of exact successive degrees gives a basis over the reals even before an operator is
    chosen. -/
private theorem basis_of_degree (hd : ∀ n : ℕ, (P n).degree = n) :
    ∃ B : Basis ℕ ℝ ℝ[X], ∀ i, B i = P i := by
  let S : Polynomial.Sequence ℝ := ⟨P, hd⟩
  exact ⟨S.basis (fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i))),
    fun _ => S.basis_eq_self _ _⟩

/-- Translation by zero determines the endpoint values by comparing the coefficient of basis vector
    zero. -/
theorem Binomial.eval_zero (b : Binomial P) (hd : ∀ n : ℕ, (P n).degree = n) (n : ℕ) :
    (P n).eval 0 = if n = 0 then 1 else 0 := by
  -- Exact degrees supply the basis. Its coordinate zero selects only index zero.
  obtain ⟨B, hB⟩ := basis_of_degree hd
  have hc (i : ℕ) : (B.coord 0) (P i) = if i = 0 then 1 else 0 := by
    rw [← hB, Basis.coord_apply, Basis.repr_self_apply]
  -- Apply that coordinate to translation by zero, which leaves the polynomial unchanged.
  have he := congrArg (B.coord 0) (b n 0)
  rw [taylor_zero, hc, map_sum, sum_eq_single 0] at he
  · simpa [map_smul, hc] using he.symm
  -- All other summands vanish under this coordinate.
  · intro i _ hi
    simp [map_smul, hc, hi]
  · simp

/-- The degree-zero member is constant and its value at zero is one. -/
theorem Binomial.zero (b : Binomial P) (hd : ∀ n : ℕ, (P n).degree = n) : P 0 = 1 := by
  have hc := eq_C_of_natDegree_eq_zero (natDegree_eq_of_degree_eq_some (hd 0))
  rw [coeff_zero_eq_eval_zero, b.eval_zero hd] at hc
  simpa using hc

/-- The binomial expansion forces the prescribed lowering map to commute with translation. -/
private theorem shift_of_lowering (b : Binomial P) (hB : Basis ℕ ℝ ℝ[X])
    (he : ∀ i, hB i = P i) (h0 : Q (P 0) = 0)
    (hl : ∀ n : ℕ, Q (P (n+1)) = ((n+1 : ℕ) : ℝ) • P n) : ShiftInvariant Q := by
  intro x p
  -- Compare the two compositions as linear maps, using the given basis.
  suffices h : Q.comp (taylor x) = (taylor x).comp Q from
    DFunLike.congr_fun h p
  apply hB.ext
  intro n
  rw [he, LinearMap.comp_apply, LinearMap.comp_apply]
  -- At index zero the translated expression still maps to zero.
  cases n with
  | zero =>
    rw [b, map_sum, sum_range_one, map_smul, h0, smul_zero, map_zero]
  | succ n =>
    -- Expand both translates and drop the term killed at index zero.
    rw [hl n, b (n+1), map_smul (taylor x), b n, map_sum, sum_range_succ',
      map_smul Q _ (P 0), h0, smul_zero, add_zero, Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    -- Lower the remaining terms and compare coefficients after shifting the index by one.
    rw [map_smul, hl, Nat.succ_sub_succ_eq_sub, smul_smul, smul_smul]
    have hc : ((n+1 : ℕ) : ℝ) * (n.choose i : ℝ) =
        ((n+1).choose (i+1) : ℝ) * ((i+1 : ℕ) : ℝ) := by
      -- Both counts choose a subset and mark one member, either choosing the subset or the marked
      -- element first.
      exact_mod_cast Nat.succ_mul_choose_eq n i
    rw [← mul_assoc ((n+1 : ℕ) : ℝ), hc]
    congr 1
    ring

/-- Every binomial sequence of exact degree n determines its own unique delta operator. -/
theorem Binomial.existsUnique_delta (b : Binomial P) (hd : ∀ n : ℕ, (P n).degree = n) :
    ∃! Q : Operator, IsDelta Q ∧ IsBasic Q P := by
  -- Define the lowering map by giving its values on the degree-ordered basis.
  obtain ⟨B, hB⟩ := basis_of_degree hd
  let Q : Operator := (B.constr ℝ) (fun i : ℕ => (i : ℝ) • P (i-1))
  have hq (i : ℕ) : Q (P i) = (i : ℝ) • P (i-1) := by
    rw [← hB i]
    exact B.constr_basis ℝ (fun j : ℕ => (j : ℝ) • P (j-1)) i
  -- At index zero the scalar is zero, so truncated subtraction causes no exception.
  have h0 : Q (P 0) = 0 := by rw [hq, Nat.cast_zero, zero_smul]
  have hl (i : ℕ) : Q (P (i+1)) = ((i+1 : ℕ) : ℝ) • P i := by rw [hq, Nat.add_sub_cancel]
  -- The linear member has nonzero slope by its degree.
  have h1 : (P 1).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (degree_ne_bot.mp (by rw [hd]; simp))
  have hX : Q X = C (P 1).leadingCoeff⁻¹ := by
    -- Its constant term vanishes, leaving a nonzero multiple of X.
    have he : P 1 = (P 1).leadingCoeff • (X : ℝ[X]) := by
      have hm := eq_X_add_C_of_degree_eq_one (show (P 1).degree = 1 by rw [hd]; simp)
      rw [coeff_zero_eq_eval_zero, b.eval_zero hd] at hm
      simpa [smul_eq_C_mul] using hm
    -- Lowering sends that multiple to one, so the image of X is the reciprocal slope.
    have he' : (P 1).leadingCoeff • Q X = 1 := by
      rw [← map_smul, ← he, hq, Nat.cast_one, one_smul, Nat.sub_self, b.zero hd]
    rw [← inv_smul_smul₀ h1 (Q X), he', smul_eq_C_mul, mul_one]
  -- Combine shift invariance and the image of X with the normalizations already proved.
  refine ⟨Q, ⟨⟨shift_of_lowering b B hB h0 hl, _, inv_ne_zero h1, hX⟩,
    ⟨b.zero hd, fun n => by rw [b.eval_zero hd]; simp, hl⟩⟩, ?_⟩
  rintro U ⟨hu, hb⟩
  -- A competing delta operator agrees on the constant and lowers every other basis element identically.
  apply B.ext
  intro i
  rw [hB]
  cases i with
  | zero => rw [h0, hb.zero, hu.on_one]
  | succ i => rw [hl, hb.lower]

/-- With the degree hypothesis, the binomial identity characterizes basic sequences of delta operators.
-/
theorem binomial_iff (hd : ∀ n : ℕ, (P n).degree = n) :
    Binomial P ↔ ∃ Q : Operator, IsDelta Q ∧ IsBasic Q P := by
  constructor
  -- Construct a lowering operator from the identity. Conversely, translate a basic polynomial.
  · intro b
    exact (b.existsUnique_delta hd).exists
  · rintro ⟨Q, h, hb⟩
    exact hb.binomial h

end Converse

section Transfer

variable {Q' : Operator} {P' : ℕ → ℝ[X]}

/-- The umbral linear equivalence carrying one basic sequence to another. -/
def transfer (b : IsBasic Q P) (h : IsDelta Q) (b' : IsBasic Q' P') (h' : IsDelta Q') :
    ℝ[X] ≃ₗ[ℝ] ℝ[X] :=
  (b.basis h).equiv (b'.basis h') (Equiv.refl ℕ)

/-- Transfer changes the basis family while keeping the index. -/
theorem transfer_apply (b : IsBasic Q P) (h : IsDelta Q) (b' : IsBasic Q' P') (h' : IsDelta Q')
    (n : ℕ) : transfer b h b' h' (P n) = P' n := by
  rw [← b.basis_apply h n, transfer, Basis.equiv_apply, b'.basis_apply]
  rfl

/-- The two delta operators are conjugate under the umbral equivalence. -/
theorem transfer_intertwines (b : IsBasic Q P) (h : IsDelta Q) (b' : IsBasic Q' P')
    (h' : IsDelta Q') (p : ℝ[X]) :
    transfer b h b' h' (Q p) = Q' (transfer b h b' h' p) := by
  let U := transfer b h b' h'
  -- Compare compositions on the source basis, which suffices by linearity.
  suffices he : U.toLinearMap.comp Q = Q'.comp U.toLinearMap from DFunLike.congr_fun he p
  apply (b.basis h).ext
  intro i
  rw [b.basis_apply]
  change transfer b h b' h' (Q (P i)) = Q' (transfer b h b' h' (P i))
  -- Both routes kill the constant. On positive indices they lower once and supply the same scalar.
  cases i with
  | zero => rw [transfer_apply, b.zero, h.on_one, map_zero, b'.zero, h'.on_one]
  | succ i => rw [transfer_apply, b.lower, b'.lower, map_smul, transfer_apply]

end Transfer

section Examples

/-- Ordinary differentiation commutes with translations by the chain rule and sends X to one. -/
theorem derivative_isDelta : IsDelta (Polynomial.derivative : Operator) := by
  constructor
  -- The inner translation has derivative one, leaving the translated derivative.
  · intro x p
    simp [taylor_apply, derivative_comp]
  · exact ⟨1, one_ne_zero, by simp⟩

/-- The power rule makes the usual monomials basic for differentiation. -/
theorem monomials_basic : IsBasic (Polynomial.derivative : Operator) (fun n => X^n) := by
  constructor
  · simp
  -- Positive powers vanish at zero.
  · intro n
    simp
  · intro n
    -- Their derivatives lower the exponent with the exponent as factor.
    rw [derivative_X_pow, Nat.add_sub_cancel, smul_eq_C_mul]

/-- Unit forward difference. -/
def forward : Operator := taylor 1 - LinearMap.id

/-- Evaluation of the operator gives a translated polynomial minus the input. -/
theorem forward_apply (p : ℝ[X]) : forward p = taylor 1 p - p := rfl

/-- At a point the result is the change over one unit step. -/
theorem forward_eval (p : ℝ[X]) (x : ℝ) :
    (forward p).eval x = p.eval (x+1) - p.eval x := by
  rw [forward_apply, eval_sub, taylor_eval]

/-- Unit forward difference is a delta operator because shifts commute and X increases by one. -/
theorem forward_isDelta : IsDelta forward := by
  constructor
  -- Interchange the two translations by adding their displacements in either order.
  · intro x p
    rw [forward_apply, forward_apply, map_sub, taylor_taylor, taylor_taylor, add_comm (1 : ℝ)]
  · exact ⟨1, one_ne_zero, by simp [forward_apply]⟩

/-- The polynomial falling factorials obey the same lowering law under unit forward difference. -/
theorem falling_basic : IsBasic forward (descPochhammer ℝ) := by
  constructor
  · simp
  -- A positive-length falling product contains a factor vanishing at zero.
  · intro n
    exact descPochhammer_ne_zero_eval_zero ℝ (by omega)
  · intro n
    -- Compare at each real argument and factor the two consecutive products.
    apply Polynomial.funext
    intro x
    -- The shared n factors leave the difference of x+1 and x-n, giving n+1.
    rw [forward_eval, descPochhammer_succ_eval n x, descPochhammer_succ_left ℝ n, eval_mul,
      eval_X, eval_comp, eval_sub, eval_X, eval_one, add_sub_cancel_right, eval_smul, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The lowering law implies the binomial identity for falling factorials. -/
theorem falling_binomial : Binomial (descPochhammer ℝ) := falling_basic.binomial forward_isDelta

/-- The linear map X^n ↦ X(X−1)⋯(X−n+1) and its inverse form a change of basis. -/
def toFalling : ℝ[X] ≃ₗ[ℝ] ℝ[X] :=
  transfer monomials_basic derivative_isDelta falling_basic forward_isDelta

/-- The basis equivalence replaces each power by a falling factorial of equal degree. -/
theorem toFalling_monomials (n : ℕ) : toFalling (X^n) = descPochhammer ℝ n :=
  transfer_apply monomials_basic derivative_isDelta falling_basic forward_isDelta n

/-- Differentiation before this basis change equals unit forward difference afterwards. -/
theorem forward_toFalling (p : ℝ[X]) : forward (toFalling p) = toFalling p.derivative :=
  (transfer_intertwines monomials_basic derivative_isDelta falling_basic forward_isDelta p).symm

/-- Exact Newton interpolation about an arbitrary real base point. -/
theorem newton_interpolation (p : ℝ[X]) (x y : ℝ) :
    p.eval (x+y) = ∑ k ∈ range (p.natDegree + 1),
      (((forward^k) p).eval x / (k ! : ℝ)) * (descPochhammer ℝ k).eval y := by
  rw [add_comm x y, ← taylor_eval, falling_basic.translate forward_isDelta p x, eval_finset_sum]
  simp only [eval_smul, smul_eq_mul]

end Examples

section Commutativity

/-- Translation invariance prevents degree growth because every Hasse derivative respects the bound. -/
theorem ShiftInvariant.natDegree_le (ht : ShiftInvariant T) (p : ℝ[X]) :
    (T p).natDegree ≤ p.natDegree := by
  -- Expand the operator and bound each summand by the input degree.
  rw [ht.expansion p]
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_smul_le _ _).trans ((natDegree_hasseDeriv_le p k).trans (Nat.sub_le _ _))

/-- The expansion may stop at any larger bound since every added power annihilates the input. -/
theorem IsBasic.expansion_up_to (b : IsBasic Q P) (h : IsDelta Q) (ht : ShiftInvariant T)
    (p : ℝ[X]) {n : ℕ} (hn : p.natDegree ≤ n) :
    T p = ∑ k ∈ range (n + 1), ((T (P k)).eval 0 / (k ! : ℝ)) • (Q^k) p := by
  -- Extend the original finite sum and check only the added indices.
  rw [b.first_expansion h ht p]
  apply sum_subset (range_mono (Nat.succ_le_succ hn))
  intro k _ hk
  -- These indices all exceed the input degree.
  rw [mem_range] at hk
  rw [h.nilpotent_on p k (by omega), smul_zero]

/-- A delta operator commutes with every shift-invariant operator by expansion in its own powers. -/
theorem IsDelta.commute (h : IsDelta Q) (ht : ShiftInvariant T) : Commute Q T := by
  change Q * T = T * Q
  -- Compare on arbitrary input and expand both sides using the degree of that input.
  apply LinearMap.ext
  intro p
  rw [Module.End.mul_apply, Module.End.mul_apply,
    h.isBasic.expansion_up_to h ht (Q p) (h.shift.natDegree_le p),
    h.isBasic.first_expansion h ht p, map_sum]
  -- Applying the delta operator on either side of each power gives the same next power.
  apply sum_congr rfl
  intro k _
  rw [map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]

/-- Two translation-invariant real-linear polynomial operators commute under composition. -/
theorem ShiftInvariant.commute {U : Operator} (ht : ShiftInvariant T) (hu : ShiftInvariant U) :
    Commute T U := by
  change T * U = U * T
  -- Compare the two compositions on an arbitrary polynomial.
  apply LinearMap.ext
  intro p
  -- Expand T in powers of ordinary differentiation, padding the shorter expansion to a common bound.
  rw [Module.End.mul_apply, Module.End.mul_apply,
    monomials_basic.expansion_up_to derivative_isDelta ht (U p) (hu.natDegree_le p),
    monomials_basic.first_expansion derivative_isDelta ht p, map_sum]
  -- The other operator commutes with differentiation and hence with each power.
  apply sum_congr rfl
  intro k _
  rw [map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply,
    ((derivative_isDelta.commute hu).pow_left k).eq]

end Commutativity

section GrossmanKatz

variable {A B : Type*} (α : Scale A) (β : Scale B)

/-- Polynomial in generated coordinates. -/
def generated (p : ℝ[X]) : A → B := GK.lift α β (fun t => p.eval t)

/-- In generated coordinates differentiate the polynomial and encode its value on the output scale. -/
theorem generated_hasD (p : ℝ[X]) (x : A) :
    GK.HasD α β (generated α β p) (generated α β p.derivative x) x := by
  rw [GK.HasD, generated, generated, GK.coord_lift]
  simp only [GK.lift, Equiv.symm_apply_apply]
  exact p.hasDerivAt _

/-- A unit step in the real coordinate corresponds to adding the encoded unit on the input scale. -/
theorem generated_forward (p : ℝ[X]) (x : A) :
    generated α β (forward p) x =
      GK.sub β (generated α β p (GK.add α x (α 1))) (generated α β p x) := by
  simp [generated, GK.lift, GK.sub, GK.add, forward_eval]

/-- In any generator pair the umbral map converts differentiation in
coordinates into a forward difference with the generated unit step. -/
theorem generated_conjugacy (p : ℝ[X]) (x : A) :
    generated α β (toFalling p.derivative) x =
      GK.sub β (generated α β (toFalling p) (GK.add α x (α 1)))
        (generated α β (toFalling p) x) := by
  rw [← forward_toFalling, generated_forward]

/-- Newton interpolation for arbitrary Grossman–Katz scales. -/
theorem generated_newton (p : ℝ[X]) (x y : A) :
    generated α β p (GK.add α x y) = β (∑ k ∈ range (p.natDegree + 1),
      (β.symm (generated α β ((forward^k) p) x) / (k ! : ℝ)) *
        (descPochhammer ℝ k).eval (α.symm y)) := by
  simp only [generated, GK.lift, GK.add, Equiv.symm_apply_apply]
  rw [newton_interpolation]

end GrossmanKatz

end GK.Umbral
