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
-/

noncomputable section
open Polynomial Finset Module
open scoped Polynomial Nat
namespace GK.Umbral

abbrev Operator := Module.End ℝ ℝ[X]

def ShiftInvariant (T : Operator) : Prop := ∀ x : ℝ, ∀ p : ℝ[X], T (taylor x p) = taylor x (T p)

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
  apply Polynomial.funext
  intro x
  have he : (T p).eval x = (T (taylor x p)).eval 0 := by
    rw [h, taylor_eval, zero_add]
  rw [he, (taylor x p).as_sum_range_C_mul_X_pow, natDegree_taylor, map_sum,
      eval_finset_sum, eval_finset_sum]
  apply sum_congr rfl
  intro k _
  rw [← smul_eq_C_mul, map_smul, eval_smul, eval_smul, taylor_coeff, smul_eq_mul,
    smul_eq_mul, mul_comm]

theorem IsDelta.on_C (h : IsDelta Q) (x : ℝ) : Q (C x) = 0 := by
  obtain ⟨c, _, hc⟩ := h.on_X
  have he := h.shift x X
  rw [taylor_X, map_add, hc, taylor_C] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

theorem IsDelta.on_one (h : IsDelta Q) : Q 1 = 0 := by rw [← C_1, h.on_C]

/-- The highest possibly nonzero coefficient after applying a delta operator. -/
theorem IsDelta.top_coeff (h : IsDelta Q) (p : ℝ[X]) (n : ℕ) (hp : p.natDegree ≤ n+1) :
    (Q p).coeff n = (Q X).eval 0 * ((n+1 : ℕ) : ℝ) * p.coeff (n+1) := by
  rw [h.shift.expansion, finset_sum_coeff, sum_eq_single 1]
  · rw [coeff_smul, hasseDeriv_coeff, smul_eq_mul, pow_one, Nat.choose_one_right, mul_assoc]
  · intro k _ hk
    by_cases hz : k = 0
    · simp [hz, h.on_one]
    rw [coeff_smul, hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+k by
      omega), mul_zero, smul_zero]
  · intro hk
    rw [mem_range] at hk
    rw [coeff_smul, hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+1 by
      omega), mul_zero, smul_zero]

/-- Every nonconstant input loses exactly one degree. -/
theorem IsDelta.degree_drop (h : IsDelta Q) {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree = n+1) : (Q p).degree = n := by
  have hn : p ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at hp
    omega
  have hl : p.coeff (n+1) ≠ 0 := by
    rw [← hp, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have hc : (Q p).coeff n ≠ 0 := by
    obtain ⟨a, ha, hq⟩ := h.on_X
    rw [h.top_coeff p n hp.le, hq, eval_C]
    exact mul_ne_zero (mul_ne_zero ha (by positivity)) hl
  have hu : (Q p).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [h.top_coeff p k (by omega), coeff_eq_zero_of_natDegree_lt (show p.natDegree < k+1 by
      omega), mul_zero]
  have hne : Q p ≠ 0 := fun e => hc (by rw [e, coeff_zero])
  rw [degree_eq_natDegree hne, natDegree_eq_of_le_of_coeff_ne_zero hu hc]

theorem IsDelta.kernel (h : IsDelta Q) (p : ℝ[X]) :
    Q p = 0 ↔ p = C (p.eval 0) := by
  constructor
  · intro he
    cases hp : p.natDegree with
    | zero =>
      rw [← coeff_zero_eq_eval_zero]
      exact eq_C_of_natDegree_eq_zero hp
    | succ n =>
      have hh := h.degree_drop hp
      simp [he] at hh
  · intro he
    exact (congrArg Q he).trans (h.on_C _)

theorem IsDelta.ext (h : IsDelta Q) {p q : ℝ[X]}
    (hd : Q p = Q q) (h0 : p.eval 0 = q.eval 0) : p = q := by
  have he := (h.kernel (p-q)).mp (by rw [map_sub, hd, sub_self])
  rw [eval_sub, h0, sub_self, map_zero] at he
  exact sub_eq_zero.mp he

theorem IsDelta.surjective (h : IsDelta Q) : Function.Surjective Q := by
  let B : Polynomial.Sequence ℝ := ⟨fun n => Q (X^(n+1)), fun n =>
    h.degree_drop (natDegree_X_pow _)⟩
  have hs := B.span (fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (B.ne_zero i)))
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact ⟨X^(k+1), rfl⟩

/-- Antidifferentiation for the chosen delta operator, fixed to vanish at zero. -/
theorem IsDelta.primitive_exists (h : IsDelta Q) (p : ℝ[X]) :
    ∃ q : ℝ[X], Q q = p ∧ q.eval 0 = 0 := by
  obtain ⟨q, hq⟩ := h.surjective p
  refine ⟨q - C (q.eval 0), ?_, ?_⟩
  · rw [map_sub, hq, h.on_C, sub_zero]
  · rw [eval_sub, eval_C, sub_self]

def IsDelta.basic (h : IsDelta Q) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => Classical.choose (h.primitive_exists (((n+1 : ℕ) : ℝ) • h.basic n))

theorem IsDelta.isBasic (h : IsDelta Q) : IsBasic Q h.basic := by
  constructor
  · rfl
  · intro n
    rw [IsDelta.basic]
    exact (Classical.choose_spec (h.primitive_exists _)).2
  · intro n
    rw [IsDelta.basic]
    exact (Classical.choose_spec (h.primitive_exists _)).1

/-- Every delta operator admits exactly one normalized basic sequence. -/
theorem IsDelta.existsUnique_basic (h : IsDelta Q) : ∃! P : ℕ → ℝ[X], IsBasic Q P := by
  refine ⟨h.basic, h.isBasic, ?_⟩
  intro P hP
  funext n
  induction n with
  | zero => rw [hP.zero, h.isBasic.zero]
  | succ n ih =>
    apply h.ext
    · rw [hP.lower, h.isBasic.lower, ih]
    · rw [hP.at_zero, h.isBasic.at_zero]

/-- Degree normalization is a consequence of the lowering and endpoint equations. -/
theorem IsBasic.degree_eq (b : IsBasic Q P) (h : IsDelta Q) (n : ℕ) :
    (P n).degree = n := by
  induction n with
  | zero => simp [b.zero]
  | succ n ih =>
    have hn : P n ≠ 0 := degree_ne_bot.mp (by rw [ih]; simp)
    have hn' : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hl : Q (P (n+1)) ≠ 0 := by rw [b.lower]; exact smul_ne_zero hn' hn
    have hd : (Q (P (n+1))).natDegree = n := by
      rw [b.lower, natDegree_smul _ hn']
      exact natDegree_eq_of_degree_eq_some ih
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

@[simp] theorem IsBasic.basis_apply (b : IsBasic Q P) (h : IsDelta Q) (i : ℕ) :
    b.basis h i = P i := by
  simp [IsBasic.basis]

theorem IsBasic.iterate (b : IsBasic Q P) (h : IsDelta Q) (n k : ℕ) :
    (Q^k) (P n) = (n.descFactorial k : ℝ) • P (n-k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    cases n with
    | zero =>
      rw [b.zero, h.on_one, map_zero, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
        Nat.cast_zero, zero_smul]
    | succ n =>
      rw [b.lower, map_smul, ih, smul_smul, Nat.succ_descFactorial_succ, Nat.cast_mul,
        Nat.succ_sub_succ_eq_sub]

theorem IsDelta.nilpotent_on (h : IsDelta Q) (p : ℝ[X]) (k : ℕ) (hk : p.natDegree < k) :
    (Q^k) p = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    cases hp : p.natDegree with
    | zero =>
      rw [eq_C_of_natDegree_eq_zero hp, h.on_C, map_zero]
    | succ n =>
      exact ih _ (by rw [natDegree_eq_of_degree_eq_some (h.degree_drop hp)]; omega)

/-- The dual coordinate of index k is evaluation at zero of Q^k, divided by k!. -/
theorem IsBasic.coordinates (b : IsBasic Q P) (h : IsDelta Q) (p : ℝ[X]) (k : ℕ) :
    (b.basis h).repr p k = ((Q^k) p).eval 0 / (k ! : ℝ) := by
  have he : (b.basis h).coord k = (k ! : ℝ)⁻¹ • ((leval 0).comp (Q^k)) := by
    apply (b.basis h).ext
    intro i
    rw [Basis.coord_apply, Basis.repr_self_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      leval_apply, b.basis_apply, b.iterate h, eval_smul, smul_eq_mul, smul_eq_mul]
    rcases lt_trichotomy i k with hi | hi | hi
    · rw [if_neg hi.ne, Nat.descFactorial_eq_zero_iff_lt.mpr hi]
      simp
    · subst i
      have hf := Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.factorial_ne_zero k)
      simp [Nat.descFactorial_self, b.zero, hf]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show i-k ≠ 0 by omega)
      rw [if_neg hi.ne', hn, b.at_zero, mul_zero, mul_zero]
  rw [← Basis.coord_apply, he, LinearMap.smul_apply, LinearMap.comp_apply, leval_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Finite Taylor reconstruction for any delta operator. -/
theorem IsBasic.reconstruct (b : IsBasic Q P) (h : IsDelta Q) (p : ℝ[X]) :
    p = ∑ k ∈ range (p.natDegree + 1), (((Q^k) p).eval 0 / (k ! : ℝ)) • P k := by
  let B := b.basis h
  have hs : (B.repr p).support ⊆ range (p.natDegree + 1) := by
    intro i hi
    rw [mem_range]
    by_contra hnot
    have he : B.repr p i = 0 := by
      rw [show B = b.basis h by rfl, b.coordinates, h.nilpotent_on p i (by omega), eval_zero,
        zero_div]
    exact Finsupp.mem_support_iff.mp hi he
  calc
    p = ∑ k ∈ (B.repr p).support, (B.repr p k) • B k := (B.linearCombination_repr p).symm
    _ = ∑ k ∈ range (p.natDegree + 1), (B.repr p k) • B k := by
      apply sum_subset hs
      intro k _ hk
      rw [show B.repr p k = 0 from not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hk), zero_smul]
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [show B = b.basis h by rfl, b.coordinates, b.basis_apply]

theorem ShiftInvariant.pow (h : ShiftInvariant T) (k : ℕ) : ShiftInvariant (T^k) := by
  intro x p
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, h, Module.End.mul_apply]

/-- Translation around any center. -/
theorem IsBasic.translate (b : IsBasic Q P) (h : IsDelta Q) (p : ℝ[X]) (x : ℝ) :
    taylor x p = ∑ k ∈ range (p.natDegree + 1), (((Q^k) p).eval x / (k ! : ℝ)) • P k := by
  rw [b.reconstruct h (taylor x p), natDegree_taylor]
  apply sum_congr rfl
  intro k _
  rw [h.shift.pow k, taylor_eval, zero_add]

/-- Rota's first expansion theorem. Each operator power is applied to the input
polynomial before summing, so there is no analytic convergence assumption. -/
theorem IsBasic.first_expansion (b : IsBasic Q P) (h : IsDelta Q) (ht : ShiftInvariant T)
    (p : ℝ[X]) :
    T p = ∑ k ∈ range (p.natDegree + 1), ((T (P k)).eval 0 / (k ! : ℝ)) • (Q^k) p := by
  apply Polynomial.funext
  intro x
  have he : (T p).eval x = (T (taylor x p)).eval 0 := by rw [ht, taylor_eval, zero_add]
  rw [he, b.translate h p x, map_sum, eval_finset_sum, eval_finset_sum]
  apply sum_congr rfl
  intro k _
  rw [map_smul, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Polynomial form of the binomial identity. -/
def Binomial (P : ℕ → ℝ[X]) : Prop :=
  ∀ n : ℕ, ∀ x : ℝ, taylor x (P n) =
    ∑ k ∈ range (n+1), ((n.choose k : ℝ) * (P (n-k)).eval x) • P k

theorem IsBasic.binomial (b : IsBasic Q P) (h : IsDelta Q) : Binomial P := by
  intro n x
  rw [b.translate h (P n) x, natDegree_eq_of_degree_eq_some (b.degree_eq h n)]
  apply sum_congr rfl
  intro k _
  have hf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [b.iterate h, eval_smul, smul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _ hf]

theorem Binomial.eval_add (b : Binomial P) (n : ℕ) (x y : ℝ) :
    (P n).eval (x+y) =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * (P k).eval x * (P (n-k)).eval y := by
  rw [← taylor_eval, b, eval_finset_sum]
  apply sum_congr rfl
  intro k _
  rw [eval_smul, smul_eq_mul]
  ring


section Converse

private theorem basis_of_degree (hd : ∀ n : ℕ, (P n).degree = n) :
    ∃ B : Basis ℕ ℝ ℝ[X], ∀ i, B i = P i := by
  let S : Polynomial.Sequence ℝ := ⟨P, hd⟩
  exact ⟨S.basis (fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i))),
    fun _ => S.basis_eq_self _ _⟩

theorem Binomial.eval_zero (b : Binomial P) (hd : ∀ n : ℕ, (P n).degree = n) (n : ℕ) :
    (P n).eval 0 = if n = 0 then 1 else 0 := by
  obtain ⟨B, hB⟩ := basis_of_degree hd
  have hc (i : ℕ) : (B.coord 0) (P i) = if i = 0 then 1 else 0 := by
    rw [← hB, Basis.coord_apply, Basis.repr_self_apply]
  have he := congrArg (B.coord 0) (b n 0)
  rw [taylor_zero, hc, map_sum, sum_eq_single 0] at he
  · simpa [map_smul, hc] using he.symm
  · intro i _ hi
    simp [map_smul, hc, hi]
  · simp

theorem Binomial.zero (b : Binomial P) (hd : ∀ n : ℕ, (P n).degree = n) : P 0 = 1 := by
  have hc := eq_C_of_natDegree_eq_zero (natDegree_eq_of_degree_eq_some (hd 0))
  rw [coeff_zero_eq_eval_zero, b.eval_zero hd] at hc
  simpa using hc

private theorem shift_of_lowering (b : Binomial P) (hB : Basis ℕ ℝ ℝ[X])
    (he : ∀ i, hB i = P i) (h0 : Q (P 0) = 0)
    (hl : ∀ n : ℕ, Q (P (n+1)) = ((n+1 : ℕ) : ℝ) • P n) : ShiftInvariant Q := by
  intro x p
  suffices h : Q.comp (taylor x) = (taylor x).comp Q from
    DFunLike.congr_fun h p
  apply hB.ext
  intro n
  rw [he, LinearMap.comp_apply, LinearMap.comp_apply]
  cases n with
  | zero =>
    rw [b, map_sum, sum_range_one, map_smul, h0, smul_zero, map_zero]
  | succ n =>
    rw [hl n, b (n+1), map_smul (taylor x), b n, map_sum, sum_range_succ',
      map_smul Q _ (P 0), h0, smul_zero, add_zero, Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul, hl, Nat.succ_sub_succ_eq_sub, smul_smul, smul_smul]
    have hc : ((n+1 : ℕ) : ℝ) * (n.choose i : ℝ) =
        ((n+1).choose (i+1) : ℝ) * ((i+1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_mul_choose_eq n i
    rw [← mul_assoc ((n+1 : ℕ) : ℝ), hc]
    congr 1
    ring

/-- Every binomial sequence of exact degree n determines its own unique delta operator. -/
theorem Binomial.existsUnique_delta (b : Binomial P) (hd : ∀ n : ℕ, (P n).degree = n) :
    ∃! Q : Operator, IsDelta Q ∧ IsBasic Q P := by
  obtain ⟨B, hB⟩ := basis_of_degree hd
  let Q : Operator := (B.constr ℝ) (fun i : ℕ => (i : ℝ) • P (i-1))
  have hq (i : ℕ) : Q (P i) = (i : ℝ) • P (i-1) := by
    rw [← hB i]
    exact B.constr_basis ℝ (fun j : ℕ => (j : ℝ) • P (j-1)) i
  have h0 : Q (P 0) = 0 := by rw [hq, Nat.cast_zero, zero_smul]
  have hl (i : ℕ) : Q (P (i+1)) = ((i+1 : ℕ) : ℝ) • P i := by rw [hq, Nat.add_sub_cancel]
  have h1 : (P 1).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (degree_ne_bot.mp (by rw [hd]; simp))
  have hX : Q X = C (P 1).leadingCoeff⁻¹ := by
    have he : P 1 = (P 1).leadingCoeff • (X : ℝ[X]) := by
      have hm := eq_X_add_C_of_degree_eq_one (show (P 1).degree = 1 by rw [hd]; simp)
      rw [coeff_zero_eq_eval_zero, b.eval_zero hd] at hm
      simpa [smul_eq_C_mul] using hm
    have he' : (P 1).leadingCoeff • Q X = 1 := by
      rw [← map_smul, ← he, hq, Nat.cast_one, one_smul, Nat.sub_self, b.zero hd]
    rw [← inv_smul_smul₀ h1 (Q X), he', smul_eq_C_mul, mul_one]
  refine ⟨Q, ⟨⟨shift_of_lowering b B hB h0 hl, _, inv_ne_zero h1, hX⟩,
    ⟨b.zero hd, fun n => by rw [b.eval_zero hd]; simp, hl⟩⟩, ?_⟩
  rintro U ⟨hu, hb⟩
  apply B.ext
  intro i
  rw [hB]
  cases i with
  | zero => rw [h0, hb.zero, hu.on_one]
  | succ i => rw [hl, hb.lower]

theorem binomial_iff (hd : ∀ n : ℕ, (P n).degree = n) :
    Binomial P ↔ ∃ Q : Operator, IsDelta Q ∧ IsBasic Q P := by
  constructor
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

theorem transfer_apply (b : IsBasic Q P) (h : IsDelta Q) (b' : IsBasic Q' P') (h' : IsDelta Q')
    (n : ℕ) : transfer b h b' h' (P n) = P' n := by
  rw [← b.basis_apply h n, transfer, Basis.equiv_apply, b'.basis_apply]
  rfl

/-- The two delta operators are conjugate under the umbral equivalence. -/
theorem transfer_intertwines (b : IsBasic Q P) (h : IsDelta Q) (b' : IsBasic Q' P')
    (h' : IsDelta Q') (p : ℝ[X]) :
    transfer b h b' h' (Q p) = Q' (transfer b h b' h' p) := by
  let U := transfer b h b' h'
  suffices he : U.toLinearMap.comp Q = Q'.comp U.toLinearMap from DFunLike.congr_fun he p
  apply (b.basis h).ext
  intro i
  rw [b.basis_apply]
  change transfer b h b' h' (Q (P i)) = Q' (transfer b h b' h' (P i))
  cases i with
  | zero => rw [transfer_apply, b.zero, h.on_one, map_zero, b'.zero, h'.on_one]
  | succ i => rw [transfer_apply, b.lower, b'.lower, map_smul, transfer_apply]

end Transfer

section Examples

theorem derivative_isDelta : IsDelta (Polynomial.derivative : Operator) := by
  constructor
  · intro x p
    simp [taylor_apply, derivative_comp]
  · exact ⟨1, one_ne_zero, by simp⟩

theorem monomials_basic : IsBasic (Polynomial.derivative : Operator) (fun n => X^n) := by
  constructor
  · simp
  · intro n
    simp
  · intro n
    rw [derivative_X_pow, Nat.add_sub_cancel, smul_eq_C_mul]

/-- Unit forward difference. -/
def forward : Operator := taylor 1 - LinearMap.id

theorem forward_apply (p : ℝ[X]) : forward p = taylor 1 p - p := rfl

theorem forward_eval (p : ℝ[X]) (x : ℝ) :
    (forward p).eval x = p.eval (x+1) - p.eval x := by
  rw [forward_apply, eval_sub, taylor_eval]

theorem forward_isDelta : IsDelta forward := by
  constructor
  · intro x p
    rw [forward_apply, forward_apply, map_sub, taylor_taylor, taylor_taylor, add_comm (1 : ℝ)]
  · exact ⟨1, one_ne_zero, by simp [forward_apply]⟩

theorem falling_basic : IsBasic forward (descPochhammer ℝ) := by
  constructor
  · simp
  · intro n
    exact descPochhammer_ne_zero_eval_zero ℝ (by omega)
  · intro n
    apply Polynomial.funext
    intro x
    rw [forward_eval, descPochhammer_succ_eval n x, descPochhammer_succ_left ℝ n, eval_mul,
      eval_X, eval_comp, eval_sub, eval_X, eval_one, add_sub_cancel_right, eval_smul, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring

theorem falling_binomial : Binomial (descPochhammer ℝ) := falling_basic.binomial forward_isDelta

/-- The linear map X^n ↦ X(X−1)⋯(X−n+1) and its inverse form a change of basis. -/
def toFalling : ℝ[X] ≃ₗ[ℝ] ℝ[X] :=
  transfer monomials_basic derivative_isDelta falling_basic forward_isDelta

theorem toFalling_monomials (n : ℕ) : toFalling (X^n) = descPochhammer ℝ n :=
  transfer_apply monomials_basic derivative_isDelta falling_basic forward_isDelta n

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

theorem ShiftInvariant.natDegree_le (ht : ShiftInvariant T) (p : ℝ[X]) :
    (T p).natDegree ≤ p.natDegree := by
  rw [ht.expansion p]
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_smul_le _ _).trans ((natDegree_hasseDeriv_le p k).trans (Nat.sub_le _ _))

theorem IsBasic.expansion_up_to (b : IsBasic Q P) (h : IsDelta Q) (ht : ShiftInvariant T)
    (p : ℝ[X]) {n : ℕ} (hn : p.natDegree ≤ n) :
    T p = ∑ k ∈ range (n + 1), ((T (P k)).eval 0 / (k ! : ℝ)) • (Q^k) p := by
  rw [b.first_expansion h ht p]
  apply sum_subset (range_mono (Nat.succ_le_succ hn))
  intro k _ hk
  rw [mem_range] at hk
  rw [h.nilpotent_on p k (by omega), smul_zero]

theorem IsDelta.commute (h : IsDelta Q) (ht : ShiftInvariant T) : Commute Q T := by
  change Q * T = T * Q
  apply LinearMap.ext
  intro p
  rw [Module.End.mul_apply, Module.End.mul_apply,
    h.isBasic.expansion_up_to h ht (Q p) (h.shift.natDegree_le p),
    h.isBasic.first_expansion h ht p, map_sum]
  apply sum_congr rfl
  intro k _
  rw [map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ]

/-- Translation-invariant polynomial operators form a commutative algebra. -/
theorem ShiftInvariant.commute {U : Operator} (ht : ShiftInvariant T) (hu : ShiftInvariant U) :
    Commute T U := by
  change T * U = U * T
  apply LinearMap.ext
  intro p
  rw [Module.End.mul_apply, Module.End.mul_apply,
    monomials_basic.expansion_up_to derivative_isDelta ht (U p) (hu.natDegree_le p),
    monomials_basic.first_expansion derivative_isDelta ht p, map_sum]
  apply sum_congr rfl
  intro k _
  rw [map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply,
    ((derivative_isDelta.commute hu).pow_left k).eq]

end Commutativity

section GrossmanKatz

variable {A B : Type*} (α : Scale A) (β : Scale B)

/-- Polynomial in generated coordinates. -/
def generated (p : ℝ[X]) : A → B := GK.lift α β (fun t => p.eval t)

theorem generated_hasD (p : ℝ[X]) (x : A) :
    GK.HasD α β (generated α β p) (generated α β p.derivative x) x := by
  rw [GK.HasD, generated, generated, GK.coord_lift]
  simp only [GK.lift, Equiv.symm_apply_apply]
  exact p.hasDerivAt _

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
