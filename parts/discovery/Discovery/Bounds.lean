import Discovery.Scalar

/-! Finite estimates for checking positive densities in the converse argument.
The estimates take a density as input. The construction of the test density
appears in `Discovery.Probes`. The proof of `close_order` chooses a positive
tolerance if the proposed comparison fails. No Taylor expansion is assumed.

What is proved, in plain words. Notation: phi(x) = x log x (`Discovery.Entropy.phi`); a
network has edges e running from a e to b e with conductance w e >= 0; for a potential h the
energy is E(h) = sum over edges of w e (h (a e) - h (b e))^2, and for a positive density u
the dissipation is prod(u) = sum over edges of w e (u (a e) - u (b e)) (log u (a e) - log u (b e)).
* `phi_lower` gives (x - 1)^2 <= 2 B (x log x - x + 1) for 0 < x <= B and B >= 1.
  On paper, the factor 2 is optimal. At B = 1, divide the centered integrand
  by (x - 1)^2 and let x approach 1 from below. The limit is 1/2 because
  the integrand and its first derivative vanish at 1 and its second derivative
  there is 1. Lean states the finite inequality.
* `entropy_lower`: if p is a probability weight and u a density with mean 1 and u <= B
  (B >= 1), then sum p (u - 1)^2 <= 2 B H with H the entropy of u under p. This is
  `phi_lower` summed with the weights.
* `edge_upper`, `prod_upper`: if every density value is at least L > 0 then
  L prod(u) <= E(u). Each edge term is the elementary bound L (x - y)(log x - log y) <= (x - y)^2.
* `sqrt_bound`, `prod_nonneg`: 4 E(sqrt u) <= prod(u), hence prod(u) >= 0. Edgewise this is
  `GK.Research.sqrt_dissipation`.
* `close_order`: if (1 - d) X <= (1 + d) Y for all 0 < d < 1 and X, Y >= 0, then X <= Y.
  It replaces a limit d -> 0 by one explicit choice of d.

Idea of the argument for `phi_lower`. Put F(r) = 2 B (phi r - (r - 1)) - (r - 1)^2. Then
F(1) = 0 and F'(r) = 2 (B log r - (r - 1)). For 0 < r <= 1, B log r <= log r <= r - 1, so F is
nonincreasing up to 1; for 1 <= r <= B, B log r >= r log r >= r - 1, so F is increasing from 1.
Either way F(x) >= F(1) = 0.

Comparison with the literature. The termwise inequality behind `sqrt_bound` is, after the
substitution a = sqrt u, b = sqrt v, the inequality (a - b)^2 <= (1/2)(a^2 - b^2) log(a/b),
which [BobkovTetali2006] reduce to in their proof of Proposition 3.6 (they credit
Diaconis and Saloff-Coste with the observation). The summed form of `phi_lower` is a known
kind of bound: [BobkovChistyakovGotze2019] state in Proposition 2.1, inequality (2.2), that
the relative entropy of one finite distribution with respect to another is at least
(1/2) sum (w - v)^2 / max(w, v). Restrict to the indices with p i > 0 (zero-weight indices
contribute nothing). With w = p u and v = p the denominator is p max(u, 1); cancelling p gives
sum p (u - 1)^2 / max(u, 1) <= 2 H, and since max(u, 1) <= B, `entropy_lower`.
Route: their proof expands the logarithm
separately for w < v and w > v; after the linear term is removed the remainder has
nonnegative coefficients and starts with the quadratic term. We instead use the sign of F'
(a different one-variable argument).
We did not find `edge_upper`, `prod_upper` or `close_order` stated in the
sources consulted; they are short calculus facts.

References
[BobkovTetali2006] S. G. Bobkov, P. Tetali, "Modified Logarithmic Sobolev Inequalities in
  Discrete Settings", J. Theoret. Probab. 19 (2006) 289-336, doi:10.1007/s10959-006-0016-3.
  See the proof of Proposition 3.6 in the author preprint, p. 10.
  https://tetali.math.gatech.edu/PUBLIS/BT_ENT.pdf#page=10
[BobkovChistyakovGotze2019] S. G. Bobkov, G. P. Chistyakov, F. Gotze, "Non-Uniform Bounds in
  the Poisson Approximation with Applications to Informational Distances. II",
  arXiv:1906.09156v1 (2019), Proposition 2.1, inequality (2.2) on p. 3,
  proof on p. 4. https://arxiv.org/pdf/1906.09156v1 -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing

/-- For 0 < x <= B with B >= 1, (x - 1)^2 <= 2 B (x log x - x + 1).
The right side is 2 B times the centered entropy integrand. Its linear
correction vanishes on averaging a mean-one density, as used in
`entropy_lower`. -/
theorem phi_lower {x B : ℝ} (hp : 0 < x) (hb : x ≤ B) (hb' : 1 ≤ B) :
    (x-1)^2 ≤ 2*B*(phi x - (x-1)) := by
  -- F(r) = 2B(phi r - (r-1)) - (r-1)^2: the claim is F(x) >= 0 = F(1).
  let F (r : ℝ) := 2*B*(phi r - (r-1)) - (r-1)^2
  -- Derivative for r > 0: phi' = log + 1 (`dphi`), so F'(r) = 2B log r - 2(r-1).
  have hd (r : ℝ) (hr : 0 < r) :
      HasDerivAt F (2*(B*log r - (r-1))) r := by
    have i := hasDerivAt_id' r
    apply ((((dphi i hr).sub (i.sub_const 1)).const_mul (2*B)).sub
      ((i.sub_const 1).fun_pow 2)).congr_deriv
    ring
  -- F(1) = 0, since phi(1) = 1 * log 1 = 0.
  have z : F 1 = 0 := by simp [F,phi]
  suffices key : F 1 ≤ F x by rw [z] at key; exact sub_nonneg.mp key
  rcases le_total x 1 with hx|hx
  -- Case x <= 1. On [x, 1], F' <= 0, so F(x) >= F(1). The first two bullets give continuity
  -- and differentiability of F from `hd`; then, with 0 < r <= 1, log r <= 0 and B >= 1 give
  -- B log r <= log r <= r - 1 (the last step is log r <= r - 1).
  · have mono : AntitoneOn F (Set.Icc x 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun r hr => (hd r (hp.trans_le hr.1)).continuousAt.continuousWithinAt
      · exact fun r hr => (hd r (hp.trans_le (interior_subset hr).1)).differentiableAt.differentiableWithinAt
      intro r hr
      obtain ⟨lo,hi⟩ := Set.mem_Icc.mp (interior_subset hr)
      have h := hp.trans_le lo
      rw [(hd r h).deriv]
      have p := mul_le_mul_of_nonpos_right hb' (Real.log_nonpos h.le hi)
      linarith [Real.log_le_sub_one_of_pos h]
    exact mono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  -- Case 1 <= x <= B. On [1, x], F' >= 0, so F(x) >= F(1). For r >= 1: log(1/r) <= 1/r - 1
  -- gives r log r >= r - 1, and B >= x >= r, log r >= 0 give B log r >= r log r >= r - 1.
  · have mono : MonotoneOn F (Set.Icc 1 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun r hr => (hd r (one_pos.trans_le hr.1)).continuousAt.continuousWithinAt
      · exact fun r hr => (hd r (one_pos.trans_le
          (interior_subset hr).1)).differentiableAt.differentiableWithinAt
      intro r hr
      obtain ⟨lo,hi⟩ := Set.mem_Icc.mp (interior_subset hr)
      have h := one_pos.trans_le lo
      rw [(hd r h).deriv]
      have u := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
      rw [Real.log_inv] at u
      have l := mul_le_mul_of_nonneg_left u h.le
      rw [mul_sub,mul_inv_cancel₀ h.ne'] at l
      have p := mul_le_mul_of_nonneg_right (hi.trans hb) (Real.log_nonneg lo)
      linarith
    exact mono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx

/-- Upper control of each nonlinear edge when both endpoints are at least L. For x, y >= L > 0:
L (x - y)(log x - log y) <= (x - y)^2.
By symmetry put the larger endpoint first, x >= y. Then log x - log y <= (x - y)/y, from
log(x/y) <= x/y - 1, and L <= y, so multiplying by L (x - y) >= 0 gives the claim. -/
theorem edge_upper {x y L : ℝ} (hl : 0 < L) (hx : L ≤ x) (hy : L ≤ y) :
    L*((x-y)*(log x-log y)) ≤ (x-y)^2 := by
  -- Reduce to the ordered case b <= a; the claim is symmetric in x and y.
  have side (a b : ℝ) (ha : L ≤ a) (hb : L ≤ b) (h : b ≤ a) :
      L*((a-b)*(log a-log b)) ≤ (a-b)^2 := by
    have ap := hl.trans_le ha
    have bp := hl.trans_le hb
    -- log(a/b) <= a/b - 1; multiplying by b gives b (log a - log b) <= a - b.
    have k := Real.log_le_sub_one_of_pos (div_pos ap bp)
    rw [Real.log_div ap.ne' bp.ne'] at k
    have d := mul_le_mul_of_nonneg_right k bp.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ bp.ne'] at d
    -- Since b >= L and log a - log b >= 0: L (log a - log b) <= b (log a - log b) <= a - b.
    have g := sub_nonneg.mpr (Real.log_le_log bp h)
    have q := mul_le_mul_of_nonneg_right hb g
    have u : L*(log a-log b) ≤ a-b := by linarith
    -- Multiply that bound by a - b >= 0.
    linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h)]
  -- Apply the ordered case in whichever order y, x fall.
  rcases le_total y x with h|h
  · exact side x y hx hy h
  · linarith only [side y x hy hx h]

variable {V E : Type*} [Fintype E]

/-- The Dirichlet energy of a potential h on the network: sum over the edges e of
w e * (h (a e) - h (b e))^2, edge e running from a e to b e. -/
def energy (a b : E → V) (w : E → ℝ) (h : V → ℝ) : ℝ :=
  ∑ e, w e * (h (a e)-h (b e))^2

/-- The dissipation (entropy production) of a positive density u: sum over the edges of
w e * (u (a e) - u (b e)) * (log u (a e) - log u (b e)). Each term is nonnegative when w e >= 0. -/
def prod (a b : E → V) (w : E → ℝ) (u : V → Pos) : ℝ :=
  ∑ e, w e * ((u (a e)).val-(u (b e)).val) *
    (log (u (a e)).val-log (u (b e)).val)

variable {a b : E → V} {w : E → ℝ}

/-- The energy is nonnegative when all conductances are: a sum of nonnegative weights
times squares. -/
theorem energy_nonneg (a b : E → V) (hw : ∀ e, 0 ≤ w e) (h : V → ℝ) :
    0 ≤ energy a b w h := sum_nonneg fun e _ => mul_nonneg (hw e) (sq_nonneg _)

/-- Square-root control of the dissipation: 4 E(sqrt u) <= prod(u). It is the edgewise
inequality 4 (sqrt y - sqrt x)^2 <= (y - x)(log y - log x) (`GK.Research.sqrt_dissipation`)
multiplied by w e >= 0 and summed. -/
theorem sqrt_bound (a b : E → V) (hw : ∀ e, 0 ≤ w e) (u : V → Pos) :
    4 * energy a b w (fun i => √(u i).val) ≤ prod a b w u := by
  -- Compare edge by edge: pull the 4 inside the sum, then use the edge inequality.
  unfold energy prod
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_left_comm,mul_assoc (w e)]
  exact mul_le_mul_of_nonneg_left (GK.Research.sqrt_dissipation (u (b e)) (u (a e))) (hw e)

/-- The dissipation is nonnegative, since it is at least 4 times an energy (`sqrt_bound`). -/
theorem prod_nonneg (a b : E → V) (hw : ∀ e, 0 ≤ w e) (u : V → Pos) :
    0 ≤ prod a b w u :=
  le_trans (mul_nonneg (by norm_num) (energy_nonneg _ _ hw _)) (sqrt_bound a b hw u)

/-- If every density value is at least L > 0, then L prod(u) <= E(u). Edge by edge this is
`edge_upper`, times w e >= 0, summed. -/
theorem prod_upper (a b : E → V) (hw : ∀ e, 0 ≤ w e)
    {u : V → Pos} {L : ℝ} (hl : 0 < L) (h : ∀ i, L ≤ (u i).val) :
    L * prod a b w u ≤ energy a b w (fun i => (u i).val) := by
  unfold prod energy
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_assoc (w e),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (edge_upper hl (h _) (h _)) (hw e)

/-- Entropy bounded below by the variance when the density is bounded above. With p a
probability weight on the finite set s, u a positive density of mean 1 under p and B >= 1 with
u i <= B for every i in s:
sum p (u - 1)^2 <= 2 B H, where H = sum p (u log u) is the entropy. -/
theorem entropy_lower {s : Finset V} {p : V → ℝ} {u : V → Pos}
    (h : Normalized s p u) {B : ℝ} (hb : 1 ≤ B) (hB : ∀ i ∈ s, (u i).val ≤ B) :
    (∑ i ∈ s, p i * ((u i).val - 1)^2) ≤ 2*B * entropy s p u := by
  calc
    _ ≤ ∑ i ∈ s, 2*B * (p i * phi (u i).val) - ∑ i ∈ s, 2*B*(p i*(u i).val - p i) := by
      -- Apply `phi_lower` at each point and multiply by the weight p i >= 0. The two sums on
      -- the right then combine into sum of 2B p (phi u - (u - 1)); `linarith` matches terms.
      rw [← sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      have l := mul_le_mul_of_nonneg_left
        (phi_lower (u i).property (hB i hi) hb) (h.nonneg i hi)
      linarith only [l]
    _ = _ := by
      -- Normalization gives sum p u = sum p = 1, so subtracting the second sum leaves 2B times
      -- the entropy.
      rw [← mul_sum,← mul_sum,sum_sub_distrib,h.mass,h.prob,sub_self,mul_zero,sub_zero]
      rfl

/-- An explicit comparison argument removes the relative tolerance. For X, Y >= 0: if
(1 - d) X <= (1 + d) Y for every 0 < d < 1, then X <= Y. This is the limit d -> 0 done
by one explicit choice of d. -/
theorem close_order {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → (1-δ)*X ≤ (1+δ)*Y) : X ≤ Y := by
  -- Suppose Y < X. Choose d = (X - Y)/(X + Y + 1), strictly between 0 and 1.
  by_contra! bad
  let δ := (X-Y)/(X+Y+1)
  have p : 0 < X+Y+1 := by positivity
  have l : 0 < δ := div_pos (sub_pos.mpr bad) p
  have v : δ < 1 := (div_lt_one p).mpr (by linarith)
  have e : δ*(X+Y+1) = X-Y := div_mul_cancel₀ _ p.ne'
  -- The hypothesis at d gives X - Y <= d (X + Y) = d (X + Y + 1) - d = (X - Y) - d < X - Y,
  -- a contradiction.
  linarith [h δ l v]
end Discovery.Entropy
