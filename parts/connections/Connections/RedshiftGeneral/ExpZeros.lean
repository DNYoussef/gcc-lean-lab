import Mathlib

/-!
# Zero count for real exponential sums (Rolle induction)

An exponential sum `E(x) = sum_{i < n} c_i exp(x lam_i)` with pairwise distinct real exponents
`lam_i` that vanishes at `n` distinct real points has every coefficient zero
(`coeff_zero_of_zeros`). This is the lemma that a nonzero sum of `n` exponentials with distinct exponents has at most `n - 1`
distinct real zeros, proved by the classical Rolle induction: divide by `exp(x lam_0)`, differentiate,
and get an `(n - 1)`-term sum with a zero strictly between each pair of consecutive zeros.

`dropped_zero_of_double` shows that a simultaneous zero of `E` and `E'` is a zero of the
derivative of the shifted sum (the differentiated `(n - 1)`-term sum). This file formalizes no
general bound that counts zeros with multiplicity.

Idea of the argument (induction on the number of terms). The empty sum has no coefficients. For
the induction step, take an `(n + 1)`-term sum `E` with `n + 1` distinct zeros, sorted
increasingly. Multiply by `exp(-x lam_0)`; this changes no zero (the factor is positive) and
makes the first term the constant `c 0`. Differentiating kills that constant and leaves a sum
of `n` terms with exponents `lam_i - lam_0` (`hasDerivAt_shift`); these are still distinct,
because the same number was subtracted from each. Apply Rolle's theorem (between two zeros of
a function that is continuous on the closed gap and differentiable inside lies a zero of its
derivative) in each of the `n` gaps between consecutive original zeros: this gives `n`
strictly increasing zeros of the shorter sum, so by induction all its coefficients vanish. For
each `i > 0`, `c i * (lam i - lam 0) = 0` then gives `c i = 0`, since the exponents are
distinct. At an original zero the remaining term is `c 0 * exp(x lam_0)`, so `c 0 = 0` too.

Comparison with the literature. A nonzero exponential sum with `n` distinct real exponents has
at most `n - 1` distinct real zeros; this is a Descartes-type bound. We opened [AlbouyFu2014],
which bounds the positive roots of a real power sum `sum a_i x^(alpha_i)` (real exponents) by
the number of sign variations of its coefficients, once equal exponents are combined, zero
coefficients are dropped and the terms are ordered by exponent (Proposition 1; proof in its
Section 2). Its proof normalizes by a factor that preserves zeros, differentiates, and compares
the root counts of a function and its derivative. The substitution `x = exp(y)` is a bijection
from the real line to the positive reals and sends `x^alpha` to `exp(alpha y)`; with `m`
nonzero coefficients there are at most `m - 1` sign variations, so the "number of terms minus
one" bound follows. The proof here is a variant: it uses the same ingredients (normalize by
`exp(-x lam_0)`, differentiate, Rolle), but inducts on the number of terms and needs only one
derivative zero per gap, since the term count drops by one; the published proof tracks sign
variations, which can stay unchanged when a term is dropped. We did not find, in the sources
consulted, a page that states the exponential-sum count itself in this form, but the count is
classical (it is the usual first example of a Chebyshev system), so we claim nothing new about it.
We cite the paper
for its sign-variation theorem and for the normalize-and-differentiate method.

References
* [AlbouyFu2014] Alain Albouy, Yanning Fu, "Some remarks about Descartes' rule of signs",
  Elemente der Mathematik 69, 2014, arXiv:1307.6842 (Proposition 1 and Section 2, full text).
-/

open Finset

noncomputable section

namespace Connections.RedshiftGeneral

/-- The exponential sum `E c lam x = sum_i c i * exp (x * lam i)`. -/
def expSum {n : Nat} (c lam : Fin n -> Real) (x : Real) : Real :=
  Finset.sum univ (fun i => c i * Real.exp (x * lam i))

/-- Derivative of an exponential sum: `E'(x) = sum_i (c_i lam_i) exp(x lam_i)`, again an
exponential sum, with coefficients `c_i lam_i`. It is the termwise chain rule
`d/dx exp(x lam) = lam exp(x lam)`, summed over the finitely many terms. -/
theorem hasDerivAt_expSum {n : Nat} (c lam : Fin n -> Real) (x : Real) :
    HasDerivAt (expSum c lam) (expSum (fun i => c i * lam i) lam x) x := by
  have h : forall i : Fin n, HasDerivAt (fun y => c i * Real.exp (y * lam i))
      (c i * (Real.exp (x * lam i) * (1 * lam i))) x :=
    fun i => (((hasDerivAt_id x).mul_const (lam i)).exp).const_mul (c i)
  have h2 := HasDerivAt.sum (u := univ) (fun i _ => h i)
  -- unfold `expSum` on both sides; for the derivative values, `simp` removes the factor `1` and
  -- `ring` rearranges `c * (e * l)` into `(c * l) * e` term by term
  convert h2 using 1
  . funext y
    simp [expSum]
  . simp only [expSum, one_mul]
    refine sum_congr rfl fun i _ => by ring

/-- A finite exponential sum is continuous, because `hasDerivAt_expSum` gives a derivative at
every real point. -/
theorem continuous_expSum {n : Nat} (c lam : Fin n -> Real) : Continuous (expSum c lam) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_expSum c lam x).continuousAt

/-- Subtracting `a` from every exponent multiplies the sum at `x` by `exp (-(x a))`. -/
theorem expSum_shift_by {n : Nat} (c lam : Fin n -> Real) (a x : Real) :
    expSum c (fun i => lam i - a) x = expSum c lam x * Real.exp (x * -a) := by
  -- distribute the common factor over the sum; termwise it is the law
  -- `exp(x (lam - a)) = exp(x lam) * exp(x (-a))`
  simp only [expSum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, <- Real.exp_add, show x * (lam i - a) = x * lam i + x * -a by ring]

/-- Exponents shifted so that the first one is `0`. -/
def shiftL {n : Nat} (lam : Fin (n + 1) -> Real) : Fin (n + 1) -> Real := fun i => lam i - lam 0

/-- Coefficients of the derivative of the shifted sum, with the (zero) first term dropped. -/
def dropC {n : Nat} (c lam : Fin (n + 1) -> Real) : Fin n -> Real :=
  fun i => c i.succ * (lam i.succ - lam 0)

/-- Exponents of the derivative of the shifted sum, first term dropped. -/
def dropL {n : Nat} (lam : Fin (n + 1) -> Real) : Fin n -> Real := fun i => lam i.succ - lam 0

/-- The shifted sum (all exponents reduced by `lam 0`) is `E(x) * exp(-x lam_0)`. Since the
factor is positive, the shifted sum has the same zeros as `E`. -/
theorem expSum_shift {n : Nat} (c lam : Fin (n + 1) -> Real) (x : Real) :
    expSum c (shiftL lam) x = expSum c lam x * Real.exp (x * -lam 0) :=
  expSum_shift_by c lam (lam 0) x

/-- The derivative of the shifted sum is the dropped `n`-term sum. Reason: in the shifted sum the
first exponent is `0`, so the first term is the constant `c 0`, whose derivative is `0`; the
term `i + 1` differentiates to `c_(i+1) * (lam_(i+1) - lam_0) * exp(x * (lam_(i+1) - lam_0))`. -/
theorem hasDerivAt_shift {n : Nat} (c lam : Fin (n + 1) -> Real) (x : Real) :
    HasDerivAt (expSum c (shiftL lam)) (expSum (dropC c lam) (dropL lam) x) x := by
  have h := hasDerivAt_expSum c (shiftL lam) x
  -- split off the first term of the sum; it contributes `0` since `lam 0 - lam 0 = 0`
  convert h using 1
  simp only [expSum, Fin.sum_univ_succ, shiftL, sub_self, mul_zero, zero_mul, zero_add, dropC,
    dropL]

/-- The dropped exponents `lam_(i+1) - lam_0` are pairwise distinct when the `lam` are. The shorter
sum uses the original indices `1` through `n` (written `i.succ` in Lean); if two shifted
exponents are equal, adding `lam_0` back gives equal original exponents, which forces the
original indices, hence the shorter-list indices, to agree. -/
theorem dropL_injective {n : Nat} {lam : Fin (n + 1) -> Real} (hlam : Function.Injective lam) :
    Function.Injective (dropL lam) := fun i k hik => by
  simp only [dropL, sub_left_inj] at hik
  exact Fin.succ_injective _ (hlam hik)

/-- If `E(a) = 0` and `E'(a) = 0`, the dropped sum also vanishes at `a`.
Reason: the dropped sum is the derivative of `E * exp(-x lam_0)`, and by the product rule its
value at `a` is `exp(-a lam_0) * (E'(a) - lam_0 * E(a))`, which is `0`. -/
theorem dropped_zero_of_double {n : Nat} (c lam : Fin (n + 1) -> Real) {a : Real}
    (h0 : expSum c lam a = 0) (h1 : expSum (fun i => c i * lam i) lam a = 0) :
    expSum (dropC c lam) (dropL lam) a = 0 := by
  have hp := (hasDerivAt_expSum c lam a).mul
    (((hasDerivAt_id a).mul_const (-lam 0)).exp)
  have he : (expSum c lam * fun y => Real.exp (id y * -lam 0)) = expSum c (shiftL lam) := by
    funext y
    rw [expSum_shift]
    rfl
  rw [he] at hp
  -- the same function has two derivative formulas at `a`; derivatives are unique, so they agree,
  -- and the product-rule one vanishes when `E(a) = E'(a) = 0`
  have hu := (hasDerivAt_shift c lam a).unique hp
  rw [hu, h0, h1]
  ring

/-- Rolle: if `a < e` are zeros of `E`, the dropped sum has a zero strictly between `a` and `e`. -/
theorem rolle_shift {n : Nat} (c lam : Fin (n + 1) -> Real) {a e : Real} (hae : a < e)
    (ha : expSum c lam a = 0) (he : expSum c lam e = 0) :
    exists z, a < z /\ z < e /\ expSum (dropC c lam) (dropL lam) z = 0 := by
  -- Rolle's theorem for the shifted sum: it vanishes at `a` and `e` (it is `E` times a positive
  -- factor), is continuous, and differentiable with derivative the dropped sum; so the derivative
  -- vanishes somewhere strictly between
  have hr := exists_hasDerivAt_eq_zero (f := expSum c (shiftL lam))
    (f' := expSum (dropC c lam) (dropL lam)) hae (continuous_expSum _ _).continuousOn
    (by rw [expSum_shift, expSum_shift, ha, he, zero_mul, zero_mul]) (fun x _ => hasDerivAt_shift c lam x)
  choose z hz hz0 using hr
  exact Exists.intro z (And.intro hz.1 (And.intro hz.2 hz0))

/-- Mean value theorem for the shifted sum: between `a < e` there is `z` where the dropped sum
equals the slope of the shifted sum over `[a, e]`. -/
theorem mvt_shift {n : Nat} (c lam : Fin (n + 1) -> Real) {a e : Real} (hae : a < e) :
    exists z, a < z /\ z < e /\ expSum (dropC c lam) (dropL lam) z
      = (expSum c (shiftL lam) e - expSum c (shiftL lam) a) / (e - a) := by
  have hr := exists_hasDerivAt_eq_slope (expSum c (shiftL lam))
    (expSum (dropC c lam) (dropL lam)) hae (continuous_expSum _ _).continuousOn
    (fun x _ => hasDerivAt_shift c lam x)
  choose z hz hz0 using hr
  exact Exists.intro z (And.intro hz.1 (And.intro hz.2 hz0))

/-- If the exponents are pairwise distinct, the dropped coefficients vanish, and `E` has a zero,
then all original coefficients vanish. Reason: `c_(i+1) * (lam_(i+1) - lam_0) = 0` with distinct
exponents gives `c_(i+1) = 0`; then `E(a) = c_0 * exp(a lam_0) = 0` and the exponential is
nonzero, so `c 0 = 0`. -/
theorem coeff_zero_of_dropC {n : Nat} {c lam : Fin (n + 1) -> Real}
    (hlam : Function.Injective lam) (hd : dropC c lam = 0) {a : Real} (ha : expSum c lam a = 0) :
    c = 0 := by
  have hs : forall i : Fin n, c i.succ = 0 := fun i => by
    have h := congrFun hd i
    simp only [dropC, Pi.zero_apply, mul_eq_zero, sub_eq_zero] at h
    rcases h with h | h
    . exact h
    . exact absurd (hlam h) (Fin.succ_ne_zero i)
  simp only [expSum, Fin.sum_univ_succ, hs, zero_mul, sum_const_zero, add_zero,
    mul_eq_zero] at ha
  funext i
  refine Fin.cases ?_ (fun i => hs i) i
  exact ha.resolve_right (Real.exp_ne_zero _)

/-- Zero count, ordered form: `n` strictly increasing zeros of an `n`-term exponential sum with
distinct exponents force every coefficient to vanish. -/
theorem coeff_zero_of_strictMono_zeros : forall (n : Nat) (c lam z : Fin n -> Real),
    Function.Injective lam -> StrictMono z -> (forall j, expSum c lam (z j) = 0) -> c = 0 := by
  intro n
  induction n with
  | zero =>
    -- there is no index in `Fin 0`, so `c` agrees pointwise with the zero function
    intro c lam z _ _ _
    funext i
    exact i.elim0
  | succ n ih =>
    intro c lam z hlam hz hzero
    -- Rolle between each pair of consecutive zeros `z j < z (j+1)` gives a zero `w j` of the
    -- dropped sum in between
    have hw : forall j : Fin n, exists w, z j.castSucc < w /\ w < z j.succ /\
        expSum (dropC c lam) (dropL lam) w = 0 := fun j =>
      rolle_shift c lam (hz (Fin.castSucc_lt_succ (i := j))) (hzero _) (hzero _)
    choose w hw1 hw2 hw0 using hw
    -- the `w j` are strictly increasing: if `i < k` then `i + 1 <= k`, so
    -- `w i < z (i+1) <= z k < w k`
    have hwm : StrictMono w := fun i k hik =>
      lt_of_lt_of_le (hw2 i) (le_of_lt (lt_of_le_of_lt
        (hz.monotone (Fin.succ_le_castSucc_iff.2 hik)) (hw1 k)))
    -- induction hypothesis on the `n`-term dropped sum with its `n` zeros `w` makes every dropped
    -- coefficient zero; `coeff_zero_of_dropC` with the original zero `z 0` recovers all of `c`
    have hd := ih (dropC c lam) (dropL lam) w (dropL_injective hlam) hwm hw0
    exact coeff_zero_of_dropC hlam hd (hzero 0)

/-- Zero count: an `n`-term exponential sum with distinct exponents and `n` distinct real zeros
is the zero sum (every coefficient vanishes). -/
theorem coeff_zero_of_zeros {n : Nat} (c lam z : Fin n -> Real) (hlam : Function.Injective lam)
    (hz : Function.Injective z) (hzero : forall j, expSum c lam (z j) = 0) : c = 0 := by
  classical
  -- sort the `n` distinct zeros into increasing order (`orderEmbOfFin`) to reduce to the
  -- strictly increasing case
  have hcard : (univ.image z).card = n := by rw [card_image_of_injective _ hz, card_fin]
  refine coeff_zero_of_strictMono_zeros n c lam (fun j => (univ.image z).orderEmbOfFin hcard j)
    hlam ((univ.image z).orderEmbOfFin hcard).strictMono fun j => ?_
  have hm := (univ.image z).orderEmbOfFin_mem hcard j
  rw [mem_image] at hm
  choose i _ hi using hm
  show expSum c lam ((univ.image z).orderEmbOfFin hcard j) = 0
  rw [<- hi]
  exact hzero i

/-- For a strictly increasing exponent list with positive last coefficient, the sum is positive
at arbitrarily large `x`. -/
theorem exists_pos_large {n : Nat} (c lam : Fin (n + 1) -> Real) (hlam : StrictMono lam)
    (hc : 0 < c (Fin.last n)) (M : Real) : exists x, M < x /\ 0 < expSum c lam x := by
  have hT : Filter.Tendsto
      (fun x => Finset.sum univ (fun i : Fin (n + 1) =>
        c i * Real.exp (x * (lam i - lam (Fin.last n)))))
      Filter.atTop
      (nhds (Finset.sum univ (fun i : Fin (n + 1) => if i = Fin.last n then c i else 0))) := by
    -- divide `E` by `exp(x lam_last)`, the positive factor with the largest exponent: the last
    -- term becomes the constant `c (last)`; for every earlier index `lam i - lam_last < 0`, so
    -- `exp(x * (lam i - lam_last)) -> 0` as `x -> infinity`. The scaled sum tends to `c (last) > 0`.
    apply tendsto_finset_sum
    intro i _
    by_cases hi : i = Fin.last n
    . subst hi
      simp
    . simp only [hi, if_false]
      have hneg : lam i - lam (Fin.last n) < 0 :=
        sub_neg.2 (hlam (Fin.lt_last_iff_ne_last.2 hi))
      have h1 := Real.tendsto_exp_atBot.comp (Filter.tendsto_id.atTop_mul_const_of_neg hneg)
      have h2 := h1.const_mul (c i)
      simpa using h2
  -- the limit is `c (last) > 0`, so the scaled sum is eventually positive; pick such an `x > M`
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hT
  have hev := (hT.eventually (lt_mem_nhds hc)).and (Filter.eventually_gt_atTop M)
  choose x hx using hev.exists
  -- the scaled sum is `E x * exp(x * -lam_last)`, a positive number; since the exponential factor
  -- is positive, `E x` is positive
  have e := expSum_shift_by c lam (lam (Fin.last n)) x
  have hpos : 0 < expSum c lam x * Real.exp (x * -lam (Fin.last n)) := by
    rw [<- e]
    exact hx.1
  exact Exists.intro x (And.intro hx.2 ((mul_pos_iff_of_pos_right (Real.exp_pos _)).1 hpos))

end Connections.RedshiftGeneral

end
