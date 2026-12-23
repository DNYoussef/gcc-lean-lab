import GrossmanKatz
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The special Colombeau algebra on the real line

Representatives are smooth in the space variable x. The regularization
parameter e tends to zero from above. Its values outside (0,1] may be
chosen freely, subject to spatial smoothness. Polynomial bounds are locally
uniform in x and required at every derivative order. The construction uses
an actual ideal quotient, so addition, multiplication and differentiation
are independent of the representatives.

Association uses weak limits against all smooth, compactly supported real
test functions. A chosen regularization of the Dirac mass and its spatial
derivative have their expected shadows. Its square is a generalized function
without any finite distributional shadow. The construction does not provide
a canonical embedding of arbitrary distributions.

The central distinction is between equality of generalized functions and
agreement under integration against smooth tests. A smooth net records one smooth
function for each resolution e. Equality in the quotient discards a difference
that decays faster than every positive power of e on compact sets, together
with all its spatial derivatives. A shadow keeps only the limiting test
integrals. Here the candidate shadow is a real-valued map on functions, tested
only on smooth functions of compact support. There is no assumption that this
map is linear or continuous.

The quotient explains why multiplication is possible. A moderate factor can
grow like an inverse power of e. A negligible factor can absorb that loss
because its decay exponent can be chosen as large as needed. A derivative
shifts each derivative bound by one order, so it respects the same equivalence.
Smooth functions enter as constant nets. For a smooth decoded function,
`D_embed_generated` connects this derivative with the encoded Grossman-Katz
derivative by mapping the real derivative value back through the output scale.

The distinction becomes visible for a narrow pulse of width e and height
proportional to 1/e. A fixed kernel of unit integral gives a point mass in
the limit. Squaring the pulse leaves an extra factor of 1/e in its integral.
Test against a bump equal to one at the centre. Multiplying the pairing by e
would give zero in the limit if the pairing had a finite limit, yet it gives
the integral of the squared kernel, strictly positive for a nonzero real test
kernel. For an odd nonzero kernel the original pulse has zero shadow, but its
square still has none. Thus even replacing two factors by associated ones can
change the result at the level of association.

The introduction of [NigschVickers2020] describes the special algebra as
moderate smooth nets modulo negligible ones and distinguishes association
from equality. It indexes nets by (0,1]. Here the index is real and the
bounds use only its approach to zero through positive values. The quotient
construction agrees at the level of these growth conditions. Spornberger (2007),
Example 3.1.24(ii), https://www.mat.univie.ac.at/~diana/uploads/publication46.pdf#page=49,
also tests a squared delta profile. Here the odd case starts with a zero shadow.

References
* [NigschVickers2020] E. A. Nigsch and J. A. Vickers, "Nonlinear generalized functions on
  manifolds", Proceedings of the Royal Society A 476 (2020), doi:10.1098/rspa.2020.0640.
-/

noncomputable section
open Filter Topology Set Asymptotics MeasureTheory
open scoped ContDiff

namespace GK.Colombeau

/-- A two-variable family. The first argument is resolution and the second is position. -/
abbrev Net := ℝ → ℝ → ℝ

/-- Smoothness in position at every resolution. No regularity in the first variable is required. -/
def Smooth (u : Net) : Prop := ∀ e, ContDiff ℝ ∞ (u e)

/-- Differentiate each spatial slice, leaving its resolution fixed. -/
def dx (u : Net) : Net := fun e => deriv (u e)
/-- The spatial derivative of order k of each slice, including the slice itself for k = 0. -/
def jet (k : ℕ) (u : Net) : Net := fun e => iteratedDeriv k (u e)

/-- Uniform O(e^m) on K as e tends to zero from the right. -/
def Bound (K : Set ℝ) (u : Net) (m : ℤ) : Prop :=
  (fun z : ℝ × ℝ => u z.1 z.2) =O[(𝓝[>] (0:ℝ)) ×ˢ 𝓟 K] (fun z => z.1 ^ m)

/-- Some integer exponent bounds the growth on K. Negative exponents allow blow-up. -/
def PolynomialGrowth (K : Set ℝ) (u : Net) : Prop := ∃ m : ℤ, Bound K u m
/-- Every integer exponent works on K, so the net beats any prescribed polynomial rate. -/
def RapidDecay (K : Set ℝ) (u : Net) : Prop := ∀ m : ℤ, Bound K u m

/-- Spatial smoothness plus a growth condition on each compact set and each jet. -/
def Controlled (P : Set ℝ → Net → Prop) (u : Net) : Prop :=
  Smooth u ∧ ∀ k K, IsCompact K → P K (jet k u)

/-- On each compact set, each derivative has some polynomial bound. Its exponent may vary. -/
abbrev Moderate := Controlled PolynomialGrowth
/-- All derivatives satisfy every power bound on every compact set. These nets represent zero. -/
abbrev Negligible := Controlled RapidDecay

variable {u v : Net} {K : Set ℝ} {m n : ℤ}

/-- For small positive e a smaller exponent gives a larger comparison function, weakening the
bound. -/
theorem Bound.weaken (hu : Bound K u m) (hn : n ≤ m) : Bound K u n := by
  -- Compare the two powers uniformly in position. It suffices to use constant one.
  unfold Bound at *
  refine hu.trans (IsBigO.of_bound' ?_)
  rw [eventually_prod_principal_iff]
  -- Eventually 0 < e < 1, so integer powers decrease as the exponent increases.
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e he h₁
  intro x _
  have hp : 0 < e := he
  change ‖e ^ m‖ ≤ ‖e ^ n‖
  simp only [Real.norm_eq_abs, abs_of_pos (zpow_pos hp _)]
  exact zpow_le_zpow_right_of_le_one₀ hp h₁.le hn

/-- Two bounds at the same exponent give one for the sum by the triangle inequality. -/
theorem Bound.add (hu : Bound K u m) (hv : Bound K v m) : Bound K (u + v) m :=
  IsBigO.add hu hv

/-- Negation preserves the bound since it preserves absolute value. -/
theorem Bound.neg (hu : Bound K u m) : Bound K (-u) m :=
  IsBigO.neg_left hu

/-- A product satisfies the bound with the sum of the exponents by multiplication of estimates. -/
theorem Bound.mul (hu : Bound K u m) (hv : Bound K v n) : Bound K (u*v) (m+n) := by
  -- Multiply the two estimates first. Positivity of e allows negative integer exponents.
  unfold Bound at *
  refine (hu.mul hv).congr' (EventuallyEq.refl _ _) ?_
  rw [EventuallyEq, eventually_prod_principal_iff]
  filter_upwards [self_mem_nhdsWithin] with e he
  exact fun _ _ => (zpow_add₀ (show (0:ℝ) < e from he).ne' m n).symm

/-- Use the smaller of the two available exponents to bound both terms of the sum. -/
theorem PolynomialGrowth.add (hu : PolynomialGrowth K u) (hv : PolynomialGrowth K v) :
    PolynomialGrowth K (u + v) := by
  obtain ⟨m,h⟩ := hu
  obtain ⟨n,h'⟩ := hv
  exact ⟨min m n, (h.weaken (min_le_left _ _)).add (h'.weaken (min_le_right _ _))⟩

/-- Adding the two witness exponents produces a growth exponent for the product. -/
theorem PolynomialGrowth.mul (hu : PolynomialGrowth K u) (hv : PolynomialGrowth K v) :
    PolynomialGrowth K (u*v) := by
  obtain ⟨m,h⟩ := hu
  obtain ⟨n,h'⟩ := hv
  exact ⟨m+n,h.mul h'⟩

/-- At any requested exponent both summands already have the required decay. -/
theorem RapidDecay.add (hu : RapidDecay K u) (hv : RapidDecay K v) :
    RapidDecay K (u+v) := fun m => (hu m).add (hv m)

/-- A rapidly decaying factor absorbs any polynomial loss in the other factor. -/
theorem RapidDecay.mul_left (hv : RapidDecay K v) (hu : PolynomialGrowth K u) :
    RapidDecay K (u*v) := by
  -- If u costs exponent m, ask v for exponent n - m to reach the desired total n.
  obtain ⟨m,h⟩ := hu
  intro n
  simpa only [add_sub_cancel] using h.mul (hv (n-m))

/-- Each slice is smooth, hence its spatial derivative is smooth as well. -/
theorem Smooth.dx (hu : Smooth u) : Smooth (GK.Colombeau.dx u) :=
  fun e => (contDiff_infty_iff_deriv.mp (hu e)).2

/-- Products of smooth nets are smooth by the product theorem on each slice. -/
theorem Smooth.mul (hu : Smooth u) (hv : Smooth v) : Smooth (u*v) :=
  fun e => (hu e).mul (hv e)

/-- Taking the k-th spatial derivative distributes over addition of smooth nets. -/
theorem Smooth.jet_add (hu : Smooth u) (hv : Smooth v) (k : ℕ) :
    jet k (u + v) = jet k u + jet k v := by
  funext e x
  exact iteratedDeriv_add ((hu e).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).contDiffAt
    ((hv e).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).contDiffAt

/-- The ordinary product rule applied at each position and resolution. -/
theorem Smooth.dx_mul (hu : Smooth u) (hv : Smooth v) :
    GK.Colombeau.dx (u*v) = GK.Colombeau.dx u * v + u * GK.Colombeau.dx v := by
  funext e x
  exact deriv_mul ((contDiff_infty_iff_deriv.mp (hu e)).1 x)
    ((contDiff_infty_iff_deriv.mp (hv e)).1 x)

/-- Order zero leaves the net unchanged, the base case for bounds on all derivatives. -/
@[simp] theorem jet_zero_order (u : Net) : jet 0 u = u := by
  funext e
  exact iteratedDeriv_zero

/-- A derivative of order k+1 is the k-th derivative of the first derivative. -/
theorem jet_succ (k : ℕ) (u : Net) : jet (k+1) u = jet k (dx u) := by
  funext e
  exact iteratedDeriv_succ'

variable {P : Set ℝ → Net → Prop}

/-- Control at every derivative order includes the next order needed for the derivative. -/
theorem Controlled.derivative (hu : Controlled P u) : Controlled P (dx u) := by
  refine ⟨hu.1.dx, fun k S hS => ?_⟩
  rw [← jet_succ]
  exact hu.2 _ S hS

/-- A condition closed under sums passes to sums of controlled nets by linearity of each
derivative. -/
theorem Controlled.sum (hadd : ∀ {S f g}, P S f → P S g → P S (f+g))
    (hu : Controlled P u) (hv : Controlled P v) : Controlled P (u+v) := by
  refine ⟨fun e => (hu.1 e).add (hv.1 e), fun k S hS => ?_⟩
  rw [hu.1.jet_add hv.1]
  exact hadd (hu.2 k S hS) (hv.2 k S hS)

/-- The product rule gives closure of all derivative orders by induction. -/
theorem Controlled.product (hadd : ∀ {S f g}, P S f → P S g → P S (f+g))
    (hmul : ∀ {S f g}, PolynomialGrowth S f → P S g → P S (f*g))
    (hu : Moderate u) (hv : Controlled P v) : Controlled P (u*v) := by
  refine ⟨hu.1.mul hv.1, ?_⟩
  intro k S hS
  -- Keep both factors general so the induction may replace either one by its derivative.
  induction k generalizing u v with
  | zero =>
    -- At order zero apply the assumed multiplication bound directly.
    have h := hmul (hu.2 0 S hS) (hv.2 0 S hS)
    simpa using h
  | succ k ih =>
    -- Differentiate once. The two product-rule terms each satisfy the induction hypothesis.
    rw [jet_succ, hu.1.dx_mul hv.1,
      (hu.1.dx.mul hv.1).jet_add (hu.1.mul hv.1.dx)]
    exact hadd (ih hu.derivative hv) (ih hu hv.derivative)

/-- Every fixed smooth real function represents a moderate net. -/
theorem moderate_constant {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    Moderate (fun _ => f) := by
  refine ⟨fun _ => h, fun k S hS => ?_⟩
  -- Each fixed derivative is continuous and therefore bounded on the compact set.
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn
    (h.continuous_iteratedDeriv k (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).continuousOn
  -- That bound does not depend on the resolution, so exponent zero works.
  refine ⟨0,IsBigO.of_bound C ?_⟩
  rw [eventually_prod_principal_iff]
  exact Eventually.of_forall fun e x hx => by simpa [jet] using hC x hx

/-- A minus sign passes through every spatial derivative and leaves its growth bound unchanged. -/
theorem moderate_neg (hu : Moderate u) : Moderate (-u) := by
  refine ⟨fun e => (hu.1 e).neg, fun k S hS => ?_⟩
  obtain ⟨m,hm⟩ := hu.2 k S hS
  -- Move the minus sign outside the iterated derivative before reusing its bound.
  have he : jet k (-u) = -jet k u := by
    funext e x
    exact iteratedDeriv_neg k (u e) x
  rw [he]
  exact ⟨m,hm.neg⟩

/-- The product rule and addition of growth exponents keep a product of moderate nets moderate. -/
theorem moderate_mul (hu : Moderate u) (hv : Moderate v) : Moderate (u*v) :=
  Controlled.product PolynomialGrowth.add PolynomialGrowth.mul hu hv

/-- The product of a moderate and a negligible net is negligible, the ideal property for the
quotient. -/
theorem negligible_mul (hu : Moderate u) (hv : Negligible v) : Negligible (u*v) :=
  Controlled.product RapidDecay.add (fun hf hg => RapidDecay.mul_left hg hf) hu hv

/-- Every derivative of the zero net vanishes, so every exponent bounds it. -/
theorem negligible_zero : Negligible 0 := by
  refine ⟨fun _ => contDiff_const, fun k S _ m => ?_⟩
  -- Successive derivatives stay zero since the derivative of a constant is zero.
  have h : jet k 0 = 0 := by
    induction k with
    | zero => exact jet_zero_order _
    | succ k ih =>
      rw [jet_succ, show dx 0 = 0 by funext e x; exact deriv_const x (0:ℝ)]
      exact ih
  rw [h]
  exact IsBigO.of_bound' (Eventually.of_forall fun _ => by simp only [Pi.zero_apply, norm_zero]; exact norm_nonneg _)

/-- Smooth moderate nets under pointwise operations. -/
def reps : Subring Net where
  carrier := {u | Moderate u}
  zero_mem' := moderate_constant (f := fun _ => 0) contDiff_const
  one_mem' := moderate_constant (f := fun _ => 1) contDiff_const
  add_mem' := Controlled.sum PolynomialGrowth.add
  neg_mem' := moderate_neg
  mul_mem' := moderate_mul

/-- The differential ideal of rapidly decreasing nets. -/
def nullIdeal : Ideal reps where
  carrier := {u | Negligible u.val}
  zero_mem' := negligible_zero
  add_mem' := fun {_ _} hu hv => Controlled.sum RapidDecay.add hu hv
  smul_mem' := fun u _ hv => negligible_mul u.property hv

/-- Special generalized functions on the real line, with a commutative ring structure. -/
abbrev G := reps ⧸ nullIdeal

/-- Send each representative to its class modulo negligible nets. -/
def mk : reps →+* G := Ideal.Quotient.mk nullIdeal

/-- Equality in the quotient means exactly that the two representatives differ by a negligible
net. -/
theorem mk_eq_iff (U V : reps) : mk U = mk V ↔ Negligible (U.val - V.val) :=
  Ideal.Quotient.eq

/-- Spatial differentiation is additive on the ring of representatives and preserves moderateness. -/
def repDeriv : reps →+ reps where
  toFun U := ⟨dx U.val, Controlled.derivative U.property⟩
  map_zero' := by
    -- Spatial differentiation kills zero and is additive on smooth slices.
    apply Subtype.ext
    funext e x
    exact deriv_const x (0:ℝ)
  map_add' U V := by
    apply Subtype.ext
    funext e x
    exact deriv_add ((contDiff_infty_iff_deriv.mp ((show Moderate U.val from U.property).1 e)).1 x)
      ((contDiff_infty_iff_deriv.mp ((show Moderate V.val from V.property).1 e)).1 x)

/-- Differentiation descends to the quotient as an additive homomorphism. -/
def D : G →+ G :=
  QuotientAddGroup.lift nullIdeal.toAddSubgroup (mk.toAddMonoidHom.comp repDeriv)
    (fun {_} h => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Controlled.derivative (show Negligible _ from h)))

/-- Differentiating a class amounts to taking the class of its representative's derivative. -/
@[simp] theorem D_mk (U : reps) : D (mk U) = mk (repDeriv U) := rfl

/-- The product rule descends from smooth representatives because the quotient respects ring
operations. -/
theorem D_mul (U V : G) : D (U*V) = D U * V + U * D V := by
  -- Choose representatives of both classes. Every quotient class has one.
  obtain ⟨u,rfl⟩ := (show Function.Surjective mk from Ideal.Quotient.mk_surjective) U
  obtain ⟨v,rfl⟩ := (show Function.Surjective mk from Ideal.Quotient.mk_surjective) V
  -- Return all ring operations to the representatives, where the spatial product rule applies.
  rw [← map_mul, D_mk, D_mk, D_mk, ← map_mul, ← map_mul, ← map_add]
  exact congrArg mk (Subtype.ext ((show Moderate u.val from u.property).1.dx_mul
    (show Moderate v.val from v.property).1))


section SmoothInclusion

/-- Uniform convergence to zero on a compact set follows even from the first power bound. -/
theorem negligible_uniform (h : Negligible u) (hK : IsCompact K) :
    Tendsto (fun z : ℝ × ℝ => u z.1 z.2) ((𝓝[>] (0:ℝ)) ×ˢ 𝓟 K) (𝓝 0) := by
  -- Use derivative order zero and decay exponent one. The comparison function e tends to zero.
  have h₁ := h.2 0 K hK 1
  rw [jet_zero_order] at h₁
  unfold Bound at h₁
  refine h₁.trans_tendsto ?_
  simp only [zpow_one]
  exact tendsto_fst.mono_right nhdsWithin_le_nhds

/-- Control on a singleton implies that a negligible net tends to zero at that point. -/
theorem negligible_pointwise (h : Negligible u) (x : ℝ) :
    Tendsto (fun e => u e x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  -- Fix the position and let only the first coordinate of the product filter vary.
  have ht : Tendsto (fun _ : ℝ => x) (𝓝[>] (0:ℝ)) (𝓟 {x}) :=
    tendsto_principal.mpr (Eventually.of_forall fun _ => rfl)
  exact (negligible_uniform h isCompact_singleton).comp (tendsto_id.prodMk ht)

/-- The ring of smooth real-valued functions. -/
def smoothRing : Subring (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := show ContDiff ℝ ∞ (fun _ : ℝ => (0:ℝ)) from contDiff_const
  one_mem' := show ContDiff ℝ ∞ (fun _ : ℝ => (1:ℝ)) from contDiff_const
  add_mem' := fun {f g} hf hg => (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  neg_mem' := fun {f} hf => (show ContDiff ℝ ∞ f from hf).neg
  mul_mem' := fun {f g} hf hg => (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)

/-- Represent a smooth function by the same function at every resolution. -/
def ordinary (f : smoothRing) : reps := ⟨fun _ => f.val,moderate_constant f.property⟩

/-- Pointwise products of smooth functions are preserved exactly. -/
def embed : smoothRing →+* G where
  toFun f := mk (ordinary f)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Two constant nets can differ negligibly only if their values coincide at every point. -/
theorem embed_injective : Function.Injective embed := by
  intro f g h
  -- Equality of classes makes the constant difference negligible.
  have hz := (mk_eq_iff (ordinary f) (ordinary g)).mp h
  apply Subtype.ext
  funext x
  -- At each x the constant difference must therefore tend both to itself and to zero.
  have hl : Tendsto (fun _ : ℝ => f.val x - g.val x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    negligible_pointwise hz x
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hl)

/-- Taking the quotient of a constant net commutes with taking its ordinary spatial derivative. -/
theorem D_embed (f : smoothRing) :
    D (embed f) = embed ⟨deriv f.val,(contDiff_infty_iff_deriv.mp f.property).2⟩ := rfl

/-- The GK derivative can be read as the derivative of a smooth decoded representative. -/
theorem D_embed_generated {A B : Type*} (α : Scale A) (β : Scale B) (f : A → B)
    (hc : ContDiff ℝ ∞ (coord α β f)) :
    ∃ g : smoothRing, D (embed ⟨coord α β f,hc⟩) = embed g ∧
      ∀ x, GK.HasD α β f (β (g.val (α.symm x))) x := by
  -- The ordinary derivative of the coordinate function is smooth. Encoding its value gives the GK
  -- derivative.
  refine ⟨⟨deriv (coord α β f),(contDiff_infty_iff_deriv.mp hc).2⟩,rfl,fun x => ?_⟩
  rw [GK.HasD,Equiv.symm_apply_apply]
  exact ((contDiff_infty_iff_deriv.mp hc).1 _).hasDerivAt

end SmoothInclusion

section Association

/-- Real smooth functions of compact support used as distribution tests. -/
def IsTest (ψ : ℝ → ℝ) : Prop := ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

/-- Differentiation preserves smoothness and does not enlarge support beyond the compact support. -/
theorem IsTest.derivative {ψ : ℝ → ℝ} (h : IsTest ψ) : IsTest (deriv ψ) :=
  ⟨(contDiff_infty_iff_deriv.mp h.1).2,h.2.deriv⟩

/-- Integrate the slice against a test at one resolution. For a continuous slice and a smooth
compactly supported test the integral is finite. -/
def pairing (u : Net) (ψ : ℝ → ℝ) (e : ℝ) : ℝ := ∫ x, u e x * ψ x

/-- Distributional association, tested against every smooth compactly supported ψ.
Only the values of T on tests are significant. -/
def HasShadow (U : G) (T : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ V : reps, mk V = U → ∀ ψ, IsTest ψ →
    Tendsto (pairing V.val ψ) (𝓝[>] (0:ℝ)) (𝓝 (T ψ))

/-- Multiplying by a smooth compactly supported test makes a continuous function integrable. -/
theorem IsTest.integrable_mul {ψ f : ℝ → ℝ} (h : IsTest ψ) (hf : Continuous f) :
    Integrable (f * ψ) :=
  (hf.mul h.1.continuous).integrable_of_hasCompactSupport h.2.mul_left

/-- Negligible nets are invisible to each test in the limit by dominated convergence. -/
theorem negligible_pairing (h : Negligible u) {ψ : ℝ → ℝ} (hψ : IsTest ψ) :
    Tendsto (pairing u ψ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  -- On the compact support of the test, uniform convergence bounds the net by one for small e.
  have hsmall : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x ∈ tsupport ψ, ‖u e x‖ ≤ 1 := by
    have ht := (negligible_uniform h hψ.2.isCompact).norm
    rw [norm_zero] at ht
    have hs : ∀ᶠ z in (𝓝[>] (0:ℝ)) ×ˢ 𝓟 (tsupport ψ), ‖u z.1 z.2‖ ≤ 1 :=
      (ht.eventually (gt_mem_nhds one_pos)).mono fun _ hx => hx.le
    exact eventually_prod_principal_iff.mp hs
  -- The absolute test function is integrable and dominates the products for small e.
  have hz : Tendsto (fun e => ∫ x, u e x * ψ x) (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖ψ x‖)
      (Eventually.of_forall fun e => (hψ.integrable_mul (h.1 e).continuous).aestronglyMeasurable)
      ?_ (hψ.1.continuous.integrable_of_hasCompactSupport hψ.2).norm ?_
    -- Outside the nonzero set the product vanishes. Inside it the uniform estimate applies.
    · filter_upwards [hsmall] with e he
      apply ae_of_all
      intro x
      by_cases h0 : ψ x = 0
      · simp [h0]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (he x (subset_tsupport ψ h0))
    -- For fixed x the net tends to zero and the test value is fixed.
    · apply ae_of_all
      intro x
      simpa only [zero_mul] using (negligible_pointwise h x).mul_const (ψ x)
  simpa only [pairing, integral_zero] using hz

/-- Against a smooth compactly supported test, if one representative's pairing converges,
every representative of the same class has the same limit. -/
theorem pairing_congr {U V : reps} (h : mk U = mk V) {ψ : ℝ → ℝ}
    (hψ : IsTest ψ) {b : ℝ}
    (ht : Tendsto (pairing V.val ψ) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (pairing U.val ψ) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  -- The difference of representatives is negligible, hence its test integral tends to zero.
  have hsub := negligible_pairing ((mk_eq_iff _ _).mp h) hψ
  have heq : pairing (U.val - V.val) ψ = fun e => pairing U.val ψ e - pairing V.val ψ e := by
    -- The compact support of the test ensures integrability, so the integral splits over subtraction.
    funext e
    simp only [pairing, Pi.sub_apply, sub_mul]
    exact integral_sub (hψ.integrable_mul (((show Moderate U.val from U.property).1 e).continuous))
      (hψ.integrable_mul (((show Moderate V.val from V.property).1 e).continuous))
  rw [heq] at hsub
  -- Add back the convergent pairing of V to recover the limit for U.
  simpa only [sub_add_cancel, zero_add] using hsub.add ht

variable {T S : (ℝ → ℝ) → ℝ} {U V : G}

/-- It suffices to test any one representative. -/
theorem hasShadow_mk_iff (u : reps) :
    HasShadow (mk u) T ↔ ∀ ψ, IsTest ψ →
      Tendsto (pairing u.val ψ) (𝓝[>] (0:ℝ)) (𝓝 (T ψ)) :=
  ⟨fun h => h u rfl,fun h _ he ψ hψ => pairing_congr he hψ (h ψ hψ)⟩

/-- Two shadows of the same class agree on each test by uniqueness of the pairing limit. -/
theorem HasShadow.unique (hT : HasShadow U T) (hS : HasShadow U S)
    {ψ : ℝ → ℝ} (hψ : IsTest ψ) : T ψ = S ψ := by
  obtain ⟨u,hu⟩ := (show Function.Surjective mk from Ideal.Quotient.mk_surjective) U
  exact tendsto_nhds_unique (hT u hu ψ hψ) (hS u hu ψ hψ)

/-- A fixed smooth function gives the same integral against each test at every resolution. -/
theorem embed_shadow (f : smoothRing) :
    HasShadow (embed f) (fun ψ => ∫ x, f.val x * ψ x) :=
  (hasShadow_mk_iff (ordinary f)).mpr fun _ _ => tendsto_const_nhds

/-- The shadow of a sum is the sum on tests, by linearity of integration and limits. -/
theorem HasShadow.add (hT : HasShadow U T) (hS : HasShadow V S) :
    HasShadow (U+V) (fun ψ => T ψ + S ψ) := by
  -- Choose representatives and use their sum as a representative of the class sum.
  obtain ⟨u,rfl⟩ := (show Function.Surjective mk from Ideal.Quotient.mk_surjective) U
  obtain ⟨v,rfl⟩ := (show Function.Surjective mk from Ideal.Quotient.mk_surjective) V
  rw [← map_add,hasShadow_mk_iff]
  intro ψ hψ
  -- Combine limits and then identify the sum of pairings with the pairing of the sum.
  refine ((hT u rfl ψ hψ).add (hS v rfl ψ hψ)).congr' (Eventually.of_forall ?_)
  intro e
  change pairing u.val ψ e + pairing v.val ψ e = pairing (u.val + v.val) ψ e
  simp only [pairing, Pi.add_apply, add_mul]
  exact (MeasureTheory.integral_add (hψ.integrable_mul (((show Moderate u.val from u.property).1 e).continuous))
    (hψ.integrable_mul (((show Moderate v.val from v.property).1 e).continuous))).symm

/-- Multiplication by a fixed smooth function transfers that factor to the test. -/
theorem HasShadow.mul_smooth (hT : HasShadow U T) (f : smoothRing) :
    HasShadow (U * embed f) (fun ψ => T (f.val * ψ)) := by
  -- Use the ordinary representative of the embedded smooth function.
  obtain ⟨u,rfl⟩ := (show Function.Surjective mk from Ideal.Quotient.mk_surjective) U
  change HasShadow (mk u * mk (ordinary f)) _
  rw [← map_mul,hasShadow_mk_iff]
  intro ψ hψ
  -- The product with the test remains smooth and supported inside its compact support.
  have ht : IsTest (f.val * ψ) := ⟨ContDiff.mul f.property hψ.1,hψ.2.mul_left⟩
  refine (hT u rfl _ ht).congr' (Eventually.of_forall ?_)
  intro e
  change pairing u.val (f.val * ψ) e = pairing (u.val * (fun _ => f.val)) ψ e
  simp only [pairing,Pi.mul_apply,mul_assoc]

/-- A spatial derivative acts on a shadow by testing against the derivative of the test with a
minus sign. -/
theorem HasShadow.derivative (hT : HasShadow U T) :
    HasShadow (D U) (fun ψ => -T (deriv ψ)) := by
  -- Represent the derivative by differentiating a slice of u.
  obtain ⟨u,rfl⟩ := (show Function.Surjective mk from Ideal.Quotient.mk_surjective) U
  rw [D_mk,hasShadow_mk_iff]
  intro ψ hψ
  -- Use the shadow hypothesis on the differentiated test and negate its limit.
  refine (hT u rfl _ hψ.derivative).neg.congr' (Eventually.of_forall ?_)
  intro e
  have hc := (show Moderate u.val from u.property).1 e
  -- Integration by parts transfers the derivative. Compact test support gives all three integrability
  -- bounds.
  have heq := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u.val e) (v := ψ) (u' := deriv (u.val e)) (v' := deriv ψ)
    (fun x => ((contDiff_infty_iff_deriv.mp hc).1 x).hasDerivAt)
    (fun x => ((contDiff_infty_iff_deriv.mp hψ.1).1 x).hasDerivAt)
    (hψ.derivative.integrable_mul hc.continuous)
    (hψ.integrable_mul (contDiff_infty_iff_deriv.mp hc).2.continuous)
    (hψ.integrable_mul hc.continuous)
  exact neg_eq_iff_eq_neg.mpr heq

/-- The zero representative pairs to zero against every test. -/
theorem shadow_zero : HasShadow 0 (fun _ => 0) := by
  rw [← map_zero mk,hasShadow_mk_iff]
  intro ψ _
  change Tendsto (fun e => pairing 0 ψ e) (𝓝[>] (0:ℝ)) (𝓝 0)
  simp only [pairing,Pi.zero_apply,zero_mul,integral_zero]
  exact tendsto_const_nhds

/-- Negation commutes with pairing and limits, so it negates the shadow. -/
theorem HasShadow.neg (hT : HasShadow U T) :
    HasShadow (-U) (fun ψ => -T ψ) := by
  obtain ⟨u,rfl⟩ := (show Function.Surjective mk from Ideal.Quotient.mk_surjective) U
  -- Negate the limit of the original pairing and move the sign through the integral.
  rw [← map_neg,hasShadow_mk_iff]
  intro ψ hψ
  refine (hT u rfl ψ hψ).neg.congr' (Eventually.of_forall ?_)
  intro e
  change -pairing u.val ψ e = pairing (-u.val) ψ e
  simp only [pairing, Pi.neg_apply, neg_mul, MeasureTheory.integral_neg]

/-- Distributional association makes sense even if neither side has a shadow. -/
def Associated (U V : G) : Prop := HasShadow (U-V) (fun _ => 0)

/-- Two classes sharing a shadow have difference with zero shadow. -/
theorem HasShadow.associated (hU : HasShadow U T) (hV : HasShadow V T) :
    Associated U V := by
  simpa only [Associated,sub_eq_add_neg,add_neg_cancel] using hU.add hV.neg

/-- Every class is associated to itself since its difference from itself is zero. -/
@[refl] theorem Associated.refl (U : G) : Associated U U := by
  simpa only [Associated,sub_self] using shadow_zero

/-- Reversing a difference preserves a zero shadow by negation. -/
@[symm] theorem Associated.symm (h : Associated U V) : Associated V U := by
  simpa only [Associated,neg_sub,neg_zero] using HasShadow.neg h

/-- Add the two differences with zero shadow and cancel the middle class. -/
theorem Associated.trans {W : G} (h : Associated U V) (h' : Associated V W) :
    Associated U W := by
  simpa only [Associated,sub_add_sub_cancel,zero_add] using HasShadow.add h h'

/-- The derivative of the difference still has zero shadow, so differentiation preserves
association. -/
theorem Associated.derivative (h : Associated U V) : Associated (D U) (D V) := by
  simpa only [Associated,map_sub,neg_zero] using HasShadow.derivative h

/-- A common embedded smooth factor can be moved onto the test and thus preserves association. -/
theorem Associated.mul_smooth (h : Associated U V) (f : smoothRing) :
    Associated (U * embed f) (V * embed f) := by
  simpa only [Associated,sub_mul] using HasShadow.mul_smooth h f

end Association

section Dirac

/-- Translate the profile to a and rescale by e. For positive e the prefactor compensates
for the change in width. The formula is defined for arbitrary profiles. -/
def scaledKernel (a : ℝ) (ρ : ℝ → ℝ) : Net :=
  fun e x => e⁻¹ * ρ (e⁻¹ * (x + -a))

variable {ρ ψ : ℝ → ℝ}

/-- For a smooth, compactly supported kernel the rescaled net is moderate.
The bound for spatial derivative k is uniform in position with order e^(-k-1). -/
theorem moderate_scaled (a : ℝ) (hρ : IsTest ρ) : Moderate (scaledKernel a ρ) := by
  -- Spatial smoothness follows by composing the kernel with an affine map at each resolution.
  have hc (e : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => ρ (e⁻¹ * (x + -a))) :=
    hρ.1.comp (show ContDiff ℝ ∞ (fun x : ℝ => e⁻¹ * (x + -a)) from
      contDiff_const.mul (contDiff_id.add contDiff_const))
  refine ⟨fun e => contDiff_const.mul (hc e), fun k S _ => ?_⟩
  -- Every derivative of the kernel still has compact support, hence a global bound by continuity.
  have hs : HasCompactSupport (iteratedDeriv k ρ) := by
    induction k with
    | zero => simpa using hρ.2
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hk : (k : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous (hρ.1.continuous_iteratedDeriv k hk)
  -- Use one inverse factor from normalization and one for each spatial derivative.
  refine ⟨-((k+1:ℕ):ℤ),IsBigO.of_bound C ?_⟩
  rw [eventually_prod_principal_iff]
  exact Eventually.of_forall fun e x _ => by
    change ‖iteratedDeriv k (fun z => e⁻¹ * ρ (e⁻¹ * (z + -a))) x‖ ≤ C * ‖e ^ (-((k+1:ℕ):ℤ))‖
    -- Translation moves the evaluation point. Scaling contributes the k-th power of the inverse
    -- scale.
    rw [iteratedDeriv_const_mul (n := k) (f := fun z => ρ (e⁻¹ * (z + -a))) e⁻¹
        ((hc e).of_le hk).contDiffAt,
      iteratedDeriv_comp_add_const k (fun z => ρ (e⁻¹*z)) (-a),
      iteratedDeriv_comp_const_mul (hρ.1.of_le hk) e⁻¹]
    have heq : e ^ (-((k+1:ℕ):ℤ)) = e⁻¹ ^ (k+1) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [heq, norm_pow, pow_succ]
    simp only [norm_mul,norm_pow]
    -- Apply the uniform kernel derivative bound and collect all k+1 factors.
    calc
      _ ≤ ‖e⁻¹‖ * (‖e⁻¹‖ ^ k * C) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (norm_nonneg _) k)) (norm_nonneg _)
      _ = _ := by ring

/-- Bundle a rescaled test kernel with its moderateness proof as a representative. -/
def profile (a : ℝ) (hρ : IsTest ρ) : reps := ⟨scaledKernel a ρ, moderate_scaled a hρ⟩

/-- For positive e, substituting x = e*y + a cancels the scale in the pairing. Mathlib's integral
is total. -/
theorem pairing_scaled (a : ℝ) (ρ ψ : ℝ → ℝ) {e : ℝ} (he : 0 < e) :
    pairing (scaledKernel a ρ) ψ e = ∫ y, ρ y * ψ (e*y+a) := by
  -- Translate to remove the centre, using invariance of Lebesgue measure.
  have ht := integral_sub_right_eq_self (μ := volume) (fun x => ρ (e⁻¹*x) * ψ (x+a)) a
  simp only [sub_add_cancel] at ht
  simp only [sub_eq_add_neg] at ht
  -- Dilation contributes the positive factor e, cancelling the factor outside the integral.
  have hr := Measure.integral_comp_inv_mul_left (fun y => ρ y * ψ (e*y+a)) e
  simp only [mul_inv_cancel_left₀ he.ne', abs_of_pos he,smul_eq_mul] at hr
  simp only [pairing, scaledKernel, mul_assoc]
  rw [MeasureTheory.integral_const_mul, ht, hr, inv_mul_cancel_left₀ he.ne']

/-- A rescaled test kernel pairs in the limit as its integral times evaluation of the test at a. -/
theorem scaled_limit (a : ℝ) (hρ : IsTest ρ) (hψ : IsTest ψ) :
    Tendsto (pairing (scaledKernel a ρ) ψ) (𝓝[>] (0:ℝ)) (𝓝 ((∫ y, ρ y)*ψ a)) := by
  -- Bound the test globally by C. After substitution, C times the absolute kernel dominates for every
  -- e.
  obtain ⟨C,hC⟩ := hψ.2.exists_bound_of_continuous hψ.1.continuous
  have h : Tendsto (fun e => ∫ y, ρ y * ψ (e*y+a)) (𝓝[>] (0:ℝ)) (𝓝 (∫ y, ρ y * ψ a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖ρ y‖*C) ?_ ?_
      ((hρ.1.continuous.integrable_of_hasCompactSupport hρ.2).norm.mul_const _) ?_
    · refine Eventually.of_forall (fun e => Continuous.aestronglyMeasurable ?_)
      exact hρ.1.continuous.mul (hψ.1.continuous.comp (by fun_prop))
    · refine Eventually.of_forall (fun e => ae_of_all _ (fun y => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    -- For fixed y the test argument approaches a, so continuity gives the pointwise limit.
    · apply ae_of_all
      intro y
      have ht : Tendsto (fun e : ℝ => e*y+a) (𝓝[>] (0:ℝ)) (𝓝 a) := by
        have h0 : Tendsto (fun e : ℝ => e) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [zero_mul,zero_add] using (h0.mul_const y).add_const a
      exact (hψ.1.continuous.continuousAt.tendsto.comp ht).const_mul _
  -- Pull the constant test value outside the integral and undo the substitution for positive e.
  rw [MeasureTheory.integral_mul_const] at h
  exact h.congr' (by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (pairing_scaled a ρ ψ he).symm)

/-- A smooth cutoff centred at a, equal to one within radius one and supported in radius two. -/
def bump (a : ℝ) : ContDiffBump a := ⟨1,2,by norm_num,by norm_num⟩

/-- A specific smooth compactly supported kernel of unit mass. -/
def mollifier : ℝ → ℝ := (bump 0).normed volume

/-- Normalizing the bump retains smoothness and compact support. -/
theorem mollifier_test : IsTest mollifier :=
  ⟨(bump 0).contDiff_normed,(bump 0).hasCompactSupport_normed⟩

/-- Normalization divides the bump by its positive integral, giving total mass one. -/
theorem mollifier_mass : (∫ y, mollifier y) = 1 := (bump 0).integral_normed

/-- A choice of generalized function representing point mass at a. -/
def delta (a : ℝ) : G := mk (profile a mollifier_test)

/-- Against a test the unit mass kernel converges to evaluation at the centre. -/
theorem delta_shadow (a : ℝ) : HasShadow (delta a) (fun ψ => ψ a) := by
  refine (hasShadow_mk_iff (profile a mollifier_test)).mpr ?_
  intro ψ hψ
  simpa only [mollifier_mass,one_mul] using scaled_limit a mollifier_test hψ

/-- The derivative of the point mass acts by the negative of the test derivative at the centre. -/
theorem D_delta_shadow (a : ℝ) : HasShadow (D (delta a)) (fun ψ => -deriv ψ a) :=
  (delta_shadow a).derivative

/-- For positive e, multiplying the pairing of the product by e gives the pairing for the
product kernel. The profiles and test are arbitrary, with total integrals on both sides. -/
theorem scaled_product (a : ℝ) (ρ σ ψ : ℝ → ℝ) {e : ℝ} (he : 0 < e) :
    e * pairing (scaledKernel a ρ * scaledKernel a σ) ψ e =
      pairing (scaledKernel a (ρ * σ)) ψ e := by
  -- Move e inside the integral. One of the two inverse scale factors cancels pointwise.
  unfold pairing
  rw [← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [scaledKernel,Pi.mul_apply]
  field_simp <;> ring

/-- Every nonzero smooth compactly supported real kernel yields a square in the algebra
which has no finite distributional limit. -/
theorem profile_sq_no_shadow (a : ℝ) (hρ : IsTest ρ) {y : ℝ} (hy : ρ y ≠ 0)
    (T : (ℝ → ℝ) → ℝ) : ¬ HasShadow (mk (profile a hρ) ^ 2) T := by
  intro h
  have hb : IsTest (bump a) := ⟨(bump a).contDiff,(bump a).hasCompactSupport⟩
  have hρ₂ : IsTest (ρ*ρ) := ⟨hρ.1.mul hρ.1,hρ.2.mul_right⟩
  -- A finite shadow would make the pairing against the centred bump converge.
  have hl : Tendsto (pairing (scaledKernel a ρ * scaledKernel a ρ) (bump a))
      (𝓝[>] (0:ℝ)) (𝓝 (T (bump a))) :=
    h (profile a hρ * profile a hρ) (by rw [map_mul,sq]) (bump a) hb
  have ht : Tendsto (fun e : ℝ => e) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  -- Multiplying by e forces a zero limit. The product formula moves the square to the kernel.
  have hz : Tendsto (pairing (scaledKernel a (ρ*ρ)) (bump a))
      (𝓝[>] (0:ℝ)) (𝓝 (0 * T (bump a))) := by
    refine (ht.mul hl).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact scaled_product a ρ ρ (bump a) he
  -- By `scaled_limit`, this limit must also equal the square integral times the bump's value at a.
  have hh := tendsto_nhds_unique hz (scaled_limit a hρ₂ hb)
  -- This continuous square is nonnegative and strictly positive somewhere, so its integral is
  -- positive.
  have hI : 0 < ∫ y, (ρ*ρ) y :=
    hρ₂.1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hρ₂.2
      (fun x => mul_self_nonneg (ρ x)) (x := y) (mul_ne_zero hy hy)
  rw [zero_mul,(bump a).one_of_mem_closedBall (Metric.mem_closedBall_self (bump a).rIn_pos.le),
    mul_one] at hh
  exact hI.ne hh

/-- On the inner closed ball the bump is one, and its normalizing integral is positive. -/
theorem mollifier_ne_zero {y : ℝ} (hy : |y| ≤ 1) : mollifier y ≠ 0 := by
  have hy' : y ∈ Metric.closedBall (0:ℝ) (bump 0).rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hy
  rw [mollifier, ContDiffBump.normed_def, (bump 0).one_of_mem_closedBall hy']
  exact div_ne_zero one_ne_zero (bump 0).integral_pos.ne'

/-- The mollifier is nonzero at zero, so the square of this point mass has no finite shadow. -/
theorem delta_sq_no_shadow (a : ℝ) (T : (ℝ → ℝ) → ℝ) :
    ¬ HasShadow (delta a ^ 2) T :=
  profile_sq_no_shadow a mollifier_test (mollifier_ne_zero (y := 0) (by norm_num)) T

/-- Association to zero is strictly weaker than equality to zero. In fact, an
element associated to zero can have a square with no distributional shadow. -/
theorem zero_shadow_square_counterexample (a : ℝ) :
    ∃ U : G, U ≠ 0 ∧ HasShadow U (fun _ => 0) ∧
      ∀ T : (ℝ → ℝ) → ℝ, ¬ HasShadow (U^2) T := by
  -- Multiply the even mollifier by x to make the profile odd while retaining compact support.
  let ρ : ℝ → ℝ := fun x => x * mollifier x
  have hρ : IsTest ρ := ⟨contDiff_id.mul mollifier_test.1,
    HasCompactSupport.mul_left (f := id) mollifier_test.2⟩
  -- At x = 1 the kernel remains nonzero. This will prevent its square from having a shadow.
  have h₁ : ρ 1 ≠ 0 :=
    mul_ne_zero one_ne_zero (mollifier_ne_zero (y := 1) (by norm_num))
  -- Reflection preserves the integral but negates an odd integrand, forcing its integral to vanish.
  have hm : (∫ x, ρ x) = 0 := by
    have he : (fun x => ρ (-x)) = fun x => -ρ x := by
      funext x
      simp only [ρ,mollifier,ContDiffBump.normed_neg,neg_mul]
    have hi := integral_neg_eq_self ρ volume
    rw [he, MeasureTheory.integral_neg] at hi
    linarith
  have hsq := profile_sq_no_shadow a hρ h₁
  refine ⟨mk (profile a hρ),?_,?_,hsq⟩
  -- If the class were zero its square would have zero shadow, contradicting the square obstruction.
  · intro he
    apply hsq (fun _ => 0)
    rw [he,zero_pow (by decide : 2 ≠ 0)]
    exact shadow_zero
  -- The scaled limit of a kernel of integral zero vanishes against every test.
  · rw [hasShadow_mk_iff]
    intro ψ hψ
    simpa only [hm,zero_mul] using scaled_limit a hρ hψ

/-- Association is incompatible with replacing both factors in a product. -/
theorem association_not_multiplicative (a : ℝ) :
    ∃ U : G, Associated U 0 ∧ ¬ Associated (U*U) 0 := by
  -- Choose the zero-shadow example. Its square cannot even have the zero shadow.
  obtain ⟨U,_,h,h'⟩ := zero_shadow_square_counterexample a
  refine ⟨U,h.associated shadow_zero,?_⟩
  simpa only [Associated,sub_zero,sq] using h' (fun _ => 0)

end Dirac
end GK.Colombeau
