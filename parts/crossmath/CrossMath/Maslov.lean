import Mathlib.Algebra.Tropical.Basic
import GrossmanKatz.Scales
import GrossmanKatz.Arithmetic

/-!
# The Maslov limit from Grossman–Katz power generators

Use ordinary logarithms on the **positive part** of each signed power arithmetic.
The convergence statements concern h approaching zero from above. The expressions
at h = 0 obtained by Lean's total division play no part. The log-sum-exp estimate
is uniform in the data. A separate result handles a fixed finite expression tree built from
real inputs, real constants, addition and multiplication.

## What is proved, in plain words
Write soft h x y = h * log (exp (x/h) + exp (y/h)), a "soft maximum" at temperature h > 0.
1. For h > 0, on the positive part, the ordinary log of the h-th power Grossman-Katz sum of exp x
   and exp y is exactly `soft h x y`, and the matching product becomes ordinary addition of logs
   (`power_add_log`, `power_mul_log`).
2. For h > 0, `soft h` is associative and ordinary addition distributes over it (`soft_assoc`,
   `soft_distrib`). The map D(t) = exp (t/h) is injective, sends `soft h x y` to D x + D y and
   x + y to D x * D y, so both laws come from the same laws for ordinary real numbers.
3. For h > 0, max x y <= soft h x y <= max x y + h log 2, and for `finiteSoft` of a nonempty
   family of n values, M <= finiteSoft <= M + h log n with M the largest value (`bounds`,
   `finite_bounds`). The error h log 2 is attained at x = y
   (`diagonal`), whatever x is.
4. For fixed real x, y, `soft h x y` tends to max x y as h tends to 0 from above. If x(h) and y(h)
   tend to finite limits a and b, then `soft h (x h) (y h)` tends to max a b (`maslov_limit`,
   `limit_moving`). The file also proves the limit for a fixed nonempty finite family and states
   the binary limit directly in GK coordinates (`finite_limit`, `gk_limit`).
5. For a fixed finite expression with real log inputs and constants, evaluate each plus with
   `soft h` and each times with ordinary addition. As h tends to 0 from above the value tends to
   the value obtained with max at each plus node. Applying `toTropical` to that limit gives the
   value of the expression in Mathlib's min-plus semiring (`Expr.limit`, `Expr.limit_in_mathlib`).
6. No GK scale has idempotent addition (`no_idempotent_scale`). On finite real log coordinates,
   the power-scale addition tends to max and the multiplication is ordinary addition for every
   h > 0.
Not proved: anything at h = 0 itself, inputs equal to negative infinity, or limits of the signed
(negative) part of the power arithmetic. Only the positive part is used.

## Idea of the argument
A GK scale is a bijective change of coordinates. To add two values, apply its inverse to each,
add the results, and apply the scale again. For h > 0 on positive inputs, the scale t -> t^h
gives (x^(1/h) + y^(1/h))^h. With x = exp a and y = exp b, taking the logarithm gives
h * log (exp (a/h) + exp (b/h)). For a nonempty family of n exponential terms, the sum is between
the largest term and n times that term. Applying the increasing function t -> h * log t to these
positive bounds gives M <= finiteSoft <= M + h log n, with M the largest input. For fixed n the
error bound tends to zero with h, so the squeeze theorem gives the limit.
Example: for a = 1, b = 0 and h = 0.1, soft = 0.1 * log (e^10 + 1), about 1.000005, already very
close to max 1 0 = 1; for a = b = 1 it equals 1 + 0.1 * log 2, so its error above the maximum is
0.1 * log 2, the largest possible at this temperature.

## Published statements and proof comparisons
[Litvinov2005] (section 2) gives h * log (exp (u/h) + exp (v/h)) as the addition at positive
temperature h, with ordinary addition as the multiplication, and states that this addition tends
to max as h tends to 0. The text consulted states the limit without a proof and does not give the
h * log 2 error bound. [Viro2000] (sections 1.5 and 2.1) uses the same operations and considers
polynomials with positive coefficients evaluated at positive real inputs, and states, with the
word "obviously" and no derivation, that the log of such a polynomial lies between the maximum of
the monomial log-forms and that maximum plus the log of the number of terms. [Blanchard2019]
(section 4, equation 23) states max <= log-sum-exp <= max + log n and obtains it by factoring out
the largest term, which leaves 1 plus terms in [0, 1], a number between 1 and n. Our proof of the
bound is the same argument written without the shift: one term attains the maximum, so the sum is
at least that term, and each of the n terms is at most the largest. The limit itself is the
squeeze theorem applied to the two-sided bound.
Coordinates. The GK power scale followed by the ordinary logarithm is the map t -> h * log t of
[Litvinov2005] (section 2), factored in two, since log (t^h) = h * log t for t > 0. It is the same
construction in other notation. [Viro2010] (section 9.2) transports the triangle addition on
positive reals by the power map x -> x^(1/h) and states that (a^(1/h) + b^(1/h))^h tends to
max a b for a different from b (limit asserted, no epsilon argument); this is the power-scale step
of our route, before the log. [Viro2010] (section 9.1) uses the logarithm D_h(x) = h ln x for
the real semiring family instead.
Generated operations. The limit to max along a power family of generators is known.
[KarimzadehEtAl2022] states Theorems 2.6 and 2.7 without proof, crediting [MesiarPap1999]. They
give limits to the sup-measure and sup-integral for the family generated by g^lambda as lambda
tends to infinity. Their Example 4.4 gives the binary addition (1/lambda) ln (exp (lambda x) + exp
(lambda y)) tending to max x y, with ordinary addition as the generated multiplication.
[ValverdeAlbacete2017] (section 2.2.3, Construction 2 and equation 25) uses the generator x^r and
states that the resulting semifields tend to the max-times semifield as r tends to infinity,
citing [MesiarPap1999] for the limit and naming Maslov and collaborators as the probable
discoverers. For r = 1/h, the generator x -> x^r, applied before adding, is the inverse of the GK
power scale t -> t^h on positive values. In log coordinates an input x represents exp x, and that
generator sends it to exp (x/h). Thus `soft h` is the exponential-generator case lambda = 1/h.
[MesiarPap1999] itself was not read; it is cited through these two papers.
Conventions. [Jain2020] (section 2.1) writes Pap's pseudo-addition as g^-1 (g x + g y) for a
monotone generator g mapping into the positive reals, and [KarimzadehEtAl2022] and
[ValverdeAlbacete2017] write it the same way. [BoruahHazarika2016] (section 2) writes the
generated sum as alpha (alpha^-1 x + alpha^-1 y), so alpha goes the other way, as in the GK
scales used here; their alpha = exp gives ordinary multiplication as the generated sum of positive
inputs. [Litvinov2005] (section 5) remarks that Pap's pseudo-analysis is related to a special
part of idempotent analysis and is not a proper part of it in general.
Not found in the sources consulted: the explicit bound M <= finiteSoft <= M + h log n for n-ary
sums stated for generated arithmetic, a published proof of the finite-expression theorem
`Expr.limit`, and a published proof of `no_idempotent_scale`.

## References
* [Litvinov2005] G. L. Litvinov, "The Maslov Dequantization, Idempotent and Tropical Mathematics:
  a Very Brief Introduction", in Idempotent Mathematics and Mathematical Physics, Contemporary
  Mathematics 377, AMS, 2005, arXiv:math/0501038 (sections 2 and 5 cited).
* [Viro2000] O. Viro, "Dequantization of Real Algebraic Geometry on Logarithmic Paper",
  3rd European Congress of Mathematics, 2000, arXiv:math/0005163 (sections 1.5 and 2.1 cited).
* [Viro2010] O. Viro, "Hyperfields for Tropical Geometry I. Hyperfields and dequantization",
  2010, arXiv:1006.3034 (sections 9.1 and 9.2 cited).
* [MesiarPap1999] R. Mesiar and E. Pap, "Idempotent integral as limit of g-integrals", Fuzzy Sets
  and Systems 102 (1999) 385-392, doi:10.1016/S0165-0114(98)00213-9 (not read; cited through the
  two papers below).
* [KarimzadehEtAl2022] M. R. Karimzadeh, B. Daraby and A. Rahimi, "Diaz-Metcalf Type Inequality
  for Sugeno and Pseudo Integrals", 2022, arXiv:2202.11526 (Theorems 2.6, 2.7, Example 4.4).
* [ValverdeAlbacete2017] F. J. Valverde-Albacete and C. Pelaez-Moreno, "The Renyi Entropies
  Operate in Positive Semifields", arXiv:1710.04728 (section 2.2.3, equation 25).
* [Jain2020] P. Jain, "Classical inequalities for pseudo-integral", 2020, arXiv:2006.06927
  (section 2.1 cited).
* [Blanchard2019] P. Blanchard, D. J. Higham and N. J. Higham, "Accurate Computation of the
  Log-Sum-Exp and Softmax Functions", 2019, arXiv:1909.03469 (section 4, equation 23).
* [BoruahHazarika2016] K. Boruah and B. Hazarika, "Some basic properties of G-Calculus and its
  applications in numerical analysis", 2016, arXiv:1607.07749 (section 2 cited).
-/

noncomputable section
namespace CrossMath.Maslov
open Real Filter Topology

/-- The soft maximum `h * log (exp (x/h) + exp (y/h))`. For `h > 0`, it is ordinary addition of
positive numbers written in the coordinates `t -> h * log t`, and its error above `max x y` is at
most `h * log 2`. Example: `x = y = 0`, `h = 2` gives `2 * log 2`. (At `h = 0`, Lean takes
`x/0 = y/0 = 0`, so the formula is `0 * log 2 = 0`. The estimates use `h > 0`.) -/
def soft (h x y : ℝ) : ℝ := h * log (exp (x/h) + exp (y/h))

/-- For `h > 0`, ordinary log carries GK addition on the positive part of the power arithmetic to
Maslov addition.
For `h > 0` the log of the GK sum of `exp x` and `exp y` in the `h`-th power arithmetic equals
`soft h x y`. This is the power-generator family of Pap's generated operations in log
coordinates; see the header. Reason: that sum is `(exp x ^ (1/h) + exp y ^ (1/h)) ^ h`, and the log of an
`h`-th power is `h` times the log. -/
theorem power_add_log {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    log (GK.add (GK.power h hh.ne') (exp x) (exp y)) = soft h x y := by
  -- Unfold `GK.add` to g (g^-1 u + g^-1 v). The inverse of the signed h-th power scale is the
  -- signed (1/h)-th power scale.
  rw [GK.add, GK.power_symm]
  -- exp x is positive, so the signed power is the plain power, and (exp x)^(1/h) = exp (x/h).
  simp only [GK.power_apply, GK.signedPow_of_nonneg _ (exp_pos _).le,
    Real.rpow_def_of_pos (exp_pos _), log_exp, ← div_eq_mul_inv]
  -- The inner sum is positive, so the outer signed h-th power is plain; log (S^h) = h * log S
  -- for S > 0 is the power rule for logarithms. What remains is `soft` unfolded.
  rw [GK.signedPow_of_nonneg _ (by positivity), log_rpow (by positivity)]
  rfl

/-- For `h > 0`, GK multiplication in the power scale is ordinary multiplication. Thus
`exp x * exp y = exp (x + y)`, and taking the logarithm gives `x + y`. -/
theorem power_mul_log {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    log (GK.mul (GK.power h hh.ne') (exp x) (exp y)) = x + y := by
  rw [GK.power_mul, ← exp_add, log_exp]

/-- For `h > 0`, decoding by `t -> exp (t/h)` turns `soft h x y` into the plain sum
`exp (x/h) + exp (y/h)`. The decoding map is injective, which is how associativity and
distributivity are transferred below. -/
theorem decode_soft {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    exp (soft h x y / h) = exp (x/h) + exp (y/h) := by
  rw [soft, mul_div_cancel_left₀ _ hh.ne', exp_log (by positivity)]

/-- For `h > 0`, `soft h` is associative. Both sides decode, by `decode_soft`, to the same sum of
three exponentials, and decoding is injective, so associativity of ordinary addition on positive
numbers gives associativity of `soft h`. -/
theorem soft_assoc {h : ℝ} (hh : 0 < h) (x y z : ℝ) :
    soft h (soft h x y) z = soft h x (soft h y z) := by
  -- To show a = b it is enough to show a/h = b/h (h is nonzero), and then exp (a/h) = exp (b/h)
  -- (exp is injective). `decode_soft` turns each side into a sum of exponentials, and
  -- (A + B) + C = A + (B + C) for reals.
  apply (div_left_inj' hh.ne').mp
  apply Real.exp_injective
  simp only [decode_soft hh, add_assoc]

/-- For `h > 0`, ordinary addition distributes over `soft h`:
`x + soft h y z = soft h (x+y) (x+z)`. In log coordinates ordinary addition represents
multiplication, so this is the law that multiplication distributes over addition. -/
theorem soft_distrib {h : ℝ} (hh : 0 < h) (x y z : ℝ) :
    x + soft h y z = soft h (x+y) (x+z) := by
  apply (div_left_inj' hh.ne').mp
  apply Real.exp_injective
  -- Same decoding as in `soft_assoc`. Splitting (x + s)/h = x/h + s/h and using exp (a + b) =
  -- exp a * exp b, the left side is exp (x/h) * (exp (y/h) + exp (z/h)), and the right side is
  -- exp (x/h) * exp (y/h) + exp (x/h) * exp (z/h): the distributive law of real numbers.
  rw [decode_soft hh, add_div, add_div, add_div, exp_add, exp_add, exp_add,
    decode_soft hh, mul_add]

/-- For `h > 0` and a nonempty finite index set `s`, the soft maximum of the values `x i`,
`i` in `s`: `h * log (sum of exp (x i / h))`. With two indices it agrees with `soft` on the two
indexed values. (The definition also accepts `h <= 0` and empty `s`; no claim is made there.) -/
def finiteSoft {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h : ℝ) : ℝ :=
  h * log (∑ i ∈ s, exp (x i / h))

/-- One term realizes the maximum and no term exceeds it. Hence for `h > 0` and a nonempty
finite `s` of size `n`: `max <= finiteSoft <= max + h * log n`. Let `M` be the largest value.
The largest exponential term is `exp (M/h)`, the sum is at least that and at most `n` times that.
Taking logarithms changes `exp (M/h)` to `M/h` and `n * exp (M/h)` to `log n + M/h`; multiplying
by `h > 0` gives the two stated bounds. -/
theorem finite_bounds {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) {h : ℝ} (hh : 0 < h) :
    s.sup' hs x ≤ finiteSoft s x h ∧
    finiteSoft s x h ≤ s.sup' hs x + h * log (s.card : ℝ) := by
  -- Write M for the largest input and S for the sum of the exponential terms.
  let M := s.sup' hs x
  let S := ∑ i ∈ s, exp (x i / h)
  -- Lower bound: some index i attains the maximum, and a single term of a sum of positive terms is
  -- at most the sum.
  have hlo : exp (M / h) ≤ S := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hs x
    unfold M S
    rw [he]
    exact Finset.single_le_sum (f := fun j => exp (x j / h)) (fun j _ => (exp_pos _).le) hi
  -- Upper bound: since h > 0, x i <= M gives x i / h <= M / h. Exponentiating bounds each term by
  -- exp (M/h), and there are n terms.
  have hhi : S ≤ (s.card : ℝ) * exp (M/h) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul s _ _ fun i hi =>
      exp_le_exp.mpr (div_le_div_of_nonneg_right (Finset.le_sup' x hi) hh.le)
  have hn : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  -- Apply h * log to the two bounds. For the lower one log (exp (M/h)) = M/h and h * (M/h) = M.
  -- For the upper one log (n * exp (M/h)) = log n + M/h, so we get M + h * log n.
  constructor
  · have hh' := mul_le_mul_of_nonneg_left (log_le_log (exp_pos _) hlo) hh.le
    rw [log_exp, mul_div_cancel₀ _ hh.ne'] at hh'
    exact hh'
  · have hh' := mul_le_mul_of_nonneg_left (log_le_log ((exp_pos _).trans_le hlo) hhi) hh.le
    rw [log_mul hn.ne' (exp_pos _).ne', log_exp, mul_add,
      mul_div_cancel₀ _ hh.ne', add_comm] at hh'
    exact hh'

/-- Fix a nonempty finite index set `s` and real values `x i`. As `h` tends to 0 from above,
`finiteSoft s x h` tends to their maximum `M`. The lower bound is `M`, and the upper bound
`M + h * log n` tends to `M` because the number `n` of indices is fixed (squeeze theorem). -/
theorem finite_limit {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Tendsto (finiteSoft s x) (𝓝[>] (0 : ℝ)) (𝓝 (s.sup' hs x)) := by
  have hu : Tendsto (fun h : ℝ => s.sup' hs x + h * log s.card) (𝓝[>] 0)
      (𝓝 (s.sup' hs x)) := by
    simpa using (tendsto_const_nhds (x := s.sup' hs x)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (log s.card) :
      Tendsto (fun h : ℝ => h * log s.card) (𝓝[>] 0) (𝓝 (0 * log s.card)))
  -- Squeeze theorem: the constant max below, the upper bound above, valid for every h > 0, which
  -- is eventually true on the right-hand side of 0.
  exact tendsto_const_nhds.squeeze' hu
    (eventually_mem_nhdsWithin.mono fun _ hh => (finite_bounds hs x hh).1)
    (eventually_mem_nhdsWithin.mono fun _ hh => (finite_bounds hs x hh).2)

/-- The two-term case of `finite_bounds`: `max x y <= soft h x y <= max x y + h * log 2` for
`h > 0`. The error is at most `h * log 2`, uniformly in `x` and `y`. -/
theorem bounds {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    max x y ≤ soft h x y ∧ soft h x y ≤ max x y + h * log 2 := by
  -- View the pair (x, y) as a function on the two-element index set Bool, so that `finite_bounds`
  -- with n = 2 applies. Each Boolean index gives x or y, so the indexed maximum is at most
  -- max x y. Both values occur, so it is at least max x y.
  let f : Bool → ℝ := fun b => if b then x else y
  have hm : Finset.univ.sup' Finset.univ_nonempty f = max x y := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      cases i <;> simp [f]
    · exact max_le (Finset.le_sup' f (Finset.mem_univ true))
        (Finset.le_sup' f (Finset.mem_univ false))
  have h' := finite_bounds Finset.univ_nonempty f hh
  rw [hm] at h'
  simpa [finiteSoft, soft, f, Fintype.sum_bool, add_comm] using h'

/-- The additive error bound cannot be reduced uniformly, even on a bounded set. At `x = y` the
soft maximum equals `x + h * log 2` exactly, so the constant `log 2` in `bounds` is sharp. Reason:
exp (x/h) + exp (x/h) = 2 * exp (x/h), whose log is log 2 + x/h. -/
theorem diagonal {h : ℝ} (hh : 0 < h) (x : ℝ) :
    soft h x x = x + h * log 2 := by
  rw [soft, ← two_mul, log_mul (by norm_num) (exp_pos _).ne', log_exp, mul_add,
    mul_div_cancel₀ _ hh.ne', add_comm]

/-- If `x h` tends to `a` and `y h` tends to `b` as `h` tends to 0 from above, then
`soft h (x h) (y h)` tends to `max a b`. This is the squeeze theorem on `bounds`. At a `plus` node
of an expression the two child values can depend on `h`, so this theorem lets the induction in
`Expr.limit` use their limits. -/
theorem limit_moving {x y : ℝ → ℝ} {a b : ℝ}
    (hx : Tendsto x (𝓝[>] 0) (𝓝 a)) (hy : Tendsto y (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun h => soft h (x h) (y h)) (𝓝[>] 0) (𝓝 (max a b)) := by
  -- Lower bound max (x h) (y h) tends to max a b because max is continuous. Upper bound adds
  -- h * log 2, which tends to 0, so it also tends to max a b. Squeeze between them.
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu := (hx.max hy).add (ht.mul_const (log 2))
  rw [zero_mul, add_zero] at hu
  exact (hx.max hy).squeeze' hu
    (eventually_mem_nhdsWithin.mono fun h hh => (bounds hh (x h) (y h)).1)
    (eventually_mem_nhdsWithin.mono fun h hh => (bounds hh (x h) (y h)).2)

/-- The Maslov limit: for fixed `x` and `y`, `soft h x y` tends to `max x y` as `h` tends to 0
from above. The constant case of `limit_moving`. -/
theorem maslov_limit (x y : ℝ) :
    Tendsto (fun h => soft h x y) (𝓝[>] 0) (𝓝 (max x y)) :=
  limit_moving tendsto_const_nhds tendsto_const_nhds

/-- A limit stated directly on the supplied GK arithmetic. The log of the GK sum of `exp x` and
`exp y` in the `h`-th power arithmetic tends to `max x y`. The limit along power generators is
known (see the header); this is its form in the GK library. The `if` assigns the function the
value `0` for `h <= 0`. The limit is taken from above, so it depends only on the values for
`h > 0`. -/
theorem gk_limit (x y : ℝ) :
    Tendsto (fun h : ℝ => if hh : 0 < h then
      log (GK.add (GK.power h hh.ne') (exp x) (exp y)) else 0)
      (𝓝[>] 0) (𝓝 (max x y)) := by
  -- For h > 0 the function equals `soft h x y` by `power_add_log`, so it has the same limit as
  -- `maslov_limit`. Equality on a neighbourhood from the right is all a one-sided limit needs.
  refine (maslov_limit x y).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [dif_pos (show 0 < h from hh), power_add_log (show 0 < h from hh)]

/-- Finite expression trees built from real log inputs, real log constants, and binary `plus` and
`times` nodes. Evaluation uses `soft h` for `plus` at positive temperature and `max` for `plus` in
the limit. In both cases `times` adds the child values in log coordinates. -/
inductive Expr (ι : Type*) where
  | input (i : ι)
  | const (c : ℝ)
  | plus (a b : Expr ι)
  | times (a b : Expr ι)

/-- Evaluate an expression with `op` as the meaning of each `plus` node; `times` always means `+`.
With `op = soft h` this is the expression at temperature `h`; with `op = max` it is its max-plus
value. -/
def Expr.eval {ι : Type*} (op : ℝ → ℝ → ℝ) (x : ι → ℝ) : Expr ι → ℝ
  | .input i => x i
  | .const c => c
  | .plus a b => op (eval op x a) (eval op x b)
  | .times a b => eval op x a + eval op x b

/-- The expression at temperature `h` tends to its max-plus value as `h` tends to 0 from above.
Induct on the expression tree. At a leaf the value is constant in `h`. At a `plus` node,
`limit_moving` gives the maximum of the two child limits, even though the child values depend on
`h`. At a `times` node the values are added, so the limit is the sum of the child limits. -/
theorem Expr.limit {ι : Type*} (p : Expr ι) (x : ι → ℝ) :
    Tendsto (fun h => p.eval (soft h) x) (𝓝[>] 0) (𝓝 (p.eval max x)) := by
  induction p with
  | input | const => exact tendsto_const_nhds
  | plus _ _ ha hb => exact limit_moving ha hb
  | times _ _ ha hb => exact ha.add hb

/-- No global change of GK coordinates can have idempotent addition. Idempotent means
`x (+) x = x` for all `x`, as max does. In any generated arithmetic the sum of `g 1` with itself is
`g (1 + 1) = g 2`, which differs from `g 1` because `g` is injective. Thus no GK scale produces
max as its addition. The limit theorems above give max-plus on finite real log coordinates as the
pointwise limit of the two power-scale operations (`maslov_limit`, `gk_limit`, `power_mul_log`). -/
theorem no_idempotent_scale {A : Type*} (g : GK.Scale A) :
    ¬ ∀ x, GK.add g x x = x := by
  intro H
  have h := H (g 1)
  simp [GK.add] at h

/-- Mathlib uses min-plus. Negation identifies it with max-plus. On finite inputs, `toTropical`
sends a real `x` to the tropical number with underlying value `-x`, and negation turns max into
min. In the corresponding extended number systems, max-plus negative infinity corresponds to the
adjoined top element on the min-plus side; `toTropical` itself never reaches it. -/
def toTropical (x : ℝ) : Tropical (WithTop ℝ) := Tropical.trop (↑(-x))

/-- Recover the original real by reading the finite underlying value of `toTropical x` and
negating it; hence `toTropical` is injective. -/
theorem toTropical_injective : Function.Injective toTropical := by
  intro x y heq
  exact neg_injective (WithTop.coe_injective (Tropical.trop_injective heq))

/-- Max-plus addition goes to Mathlib's tropical addition (which is min): -max x y = min (-x) (-y),
and `trop` turns min into the tropical sum. -/
theorem toTropical_max (x y : ℝ) :
    toTropical (max x y) = toTropical x + toTropical y := by
  -- Negation reverses order, so -max x y = min (-x) (-y); check by cases x <= y or y <= x.
  have h : -(max x y) = min (-x) (-y) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
    · rw [max_eq_left h, min_eq_left (neg_le_neg h)]
  rw [toTropical, h, WithTop.coe_min, Tropical.trop_min]
  rfl

/-- Ordinary addition of reals goes to Mathlib's tropical multiplication, since -(x+y) = -x + -y
and tropical multiplication is the addition of the underlying values. -/
theorem toTropical_add (x y : ℝ) :
    toTropical (x+y) = toTropical x * toTropical y := by
  rw [toTropical, neg_add, WithTop.coe_add, Tropical.trop_add]
  rfl

/-- The real `0` is the identity for ordinary addition, so it maps to the identity `1` for
tropical multiplication. -/
theorem toTropical_zero : toTropical 0 = 1 := by
  simp [toTropical]

/-- Evaluate the same expression directly in Mathlib's tropical semiring, with `plus` the
tropical sum, `times` the tropical product, and inputs and constants sent by `toTropical`. -/
def Expr.tropical {ι : Type*} (x : ι → ℝ) : Expr ι → Tropical (WithTop ℝ)
  | .input i => toTropical (x i)
  | .const c => toTropical c
  | .plus a b => tropical x a + tropical x b
  | .times a b => tropical x a * tropical x b

/-- The limit of an expression exists and, sent by `toTropical`, equals the expression evaluated
in Mathlib's tropical semiring. By `Expr.limit` the real limit is `p.eval max x`. To identify its
image under `toTropical`, induct on the expression: `toTropical_max` handles `plus` nodes and
`toTropical_add` handles `times` nodes. -/
theorem Expr.limit_in_mathlib {ι : Type*} (p : Expr ι) (x : ι → ℝ) :
    ∃ l, Tendsto (fun h => p.eval (soft h) x) (𝓝[>] 0) (𝓝 l) ∧
      toTropical l = p.tropical x := by
  refine ⟨p.eval max x, p.limit x, ?_⟩
  induction p with
  | input | const => rfl
  | plus _ _ ha hb => rw [eval, toTropical_max, ha, hb, tropical]
  | times _ _ ha hb => rw [eval, toTropical_add, ha, hb, tropical]

end CrossMath.Maslov
