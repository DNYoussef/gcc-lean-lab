import CrossMath.Maslov
import GrossmanKatz.Geometric
import Synergetics.FCCShell

/-!
# Positive frequency, area, volume and actual FCC shell counts

The integer counts and radii determine the secants and their limit. The proof bounds
the slopes using a particular polynomial interpolant.

Grossman [Grossman1983], pp. 23 and 25-26, characterizes power functions by
constant bigeometric derivative on the positive axis. Taking the logarithm of
this derivative gives elasticity, the slope after taking logs on both axes.
Compare [KaymakYalcin2023], equation (20). Here `elasticity_iff_power` fixes the
exponent. In log coordinates the graph is a straight line whose intercept
determines the positive multiplier. Area and volume give slopes two and three.

The FCC example on p. 2374 of [ConwaySloane1997] differences cumulative lattice counts to obtain
ten times the squared radius plus two. The imported shell theorem counts sites on the boundary
by slices. Its formula starts at radius one. The polynomial has the wrong value at zero. For
adjacent positive radii, `secant_bounds` uses the mean value theorem on the log plot of this
polynomial and `secant_limit` squeezes the slopes to two.

References
[Grossman1983] M. Grossman, Bigeometric Calculus: A System with a Scale-Free
Derivative, Archimedes Foundation, 1983, isbn:0977117030.
[KaymakYalcin2023] S. Kaymak and N. Yalcin, On Bigeometric Laplace Integral Transform, Journal
of the Institute of Science and Technology 13(3), 2023, doi:10.21597/jist.1283580.
[ConwaySloane1997] J. H. Conway and N. J. A. Sloane, Low-dimensional lattices. VII. Coordination
sequences, Proc. R. Soc. Lond. A 453, 1997, doi:10.1098/rspa.1997.0126.
-/
noncomputable section
namespace CrossMath.Frequency
open GK Synergetics Filter Topology Real

/-- A full converse, with the exponent fixed in advance. -/
theorem elasticity_iff_power (f : Pos → Pos) (p : ℝ) :
    (∀ a, HasD geometric geometric f (geometric p) a) ↔
    ∃ C : ℝ, 0 < C ∧ ∀ a : Pos, (f a).val = C * a.val ^ p := by
  -- A constant derivative in log coordinates gives a linear function plus an intercept.
  rw [const_derivative_iff]
  constructor
  -- Exponentiating the intercept provides the positive multiplier.
  · rintro ⟨c, rfl⟩
    exact ⟨exp c, exp_pos c, bigeometric_uniform p c⟩
  -- Conversely take the log of the given positive multiplier to recover the intercept.
  · rintro ⟨c, hc, hf⟩
    refine ⟨log c, ?_⟩
    funext a
    apply Subtype.ext
    rw [bigeometric_uniform, exp_log hc, hf]

/-- Rescaling either axis by a positive factor leaves the encoded exponent of a positive power
law unchanged. -/
theorem power_rescaled {f : Pos → Pos} {p C : ℝ} (hc : 0 < C)
    (hf : ∀ a : Pos, (f a).val = C * a.val ^ p) (u v a : Pos) :
    HasD geometric geometric (shift geometric geometric u v f)
      (geometric p) (GK.add geometric a u) := by
  rw [bigeometric_scale_free]
  exact (elasticity_iff_power f p).mpr ⟨C, hc, hf⟩ a

/-- Heron's area formula expressed in squared side lengths in the imported metric. -/
def area (a b c : Point) : ℝ :=
  √(4 * edgeSq a b * edgeSq a c - (edgeSq a b + edgeSq a c - edgeSq b c)^2) / 4

/-- Dilating both endpoints multiplies their squared distance by the square of the factor. -/
theorem scale_edgeSq (a b : Point) (r : ℝ) :
    edgeSq (r • a) (r • b) = r^2 * edgeSq a b := by
  simp only [edgeSq, Pi.smul_apply, smul_eq_mul]
  ring

/-- Area scales quadratically since the expression under the square root scales by the fourth
power. -/
theorem scale_area (a b c : Point) (r : ℝ) :
    area (r • a) (r • b) (r • c) = r^2 * area a b c := by
  unfold area
  -- Each squared side picks up the same factor. Name the three unscaled values.
  rw [scale_edgeSq, scale_edgeSq, scale_edgeSq]
  set x := edgeSq a b
  set y := edgeSq a c
  set z' := edgeSq b c
  -- Factor out a square. Its square root is the square of the dilation, even for negative
  -- factors.
  rw [show 4 * (r^2*x) * (r^2*y) - (r^2*x + r^2*y - r^2*z')^2 =
      (r^2)^2 * (4*x*y - (x+y-z')^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  ring

/-- The reference triangle has unit sides, so its area is the square root of three divided by
four. -/
theorem reference_area : area v w z = √3 / 4 := by
  obtain ⟨h₁, h₂, _, h₃, _, _⟩ := reference_regular
  norm_num [area, h₁, h₂, h₃]

/-- A triangle of positive area stays in the positive range at every positive scale. -/
def surface (a b c : Point) (ha : 0 < area a b c) (x : Pos) : Pos :=
  ⟨area (x.val • a) (x.val • b) (x.val • c), by
    rw [scale_area]
    exact mul_pos (pow_pos x.property _) ha⟩

/-- Scale a tetrahedron of positive volume to obtain a positive function of the dilation factor. -/
def solid (a b c d : Point) (hv : 0 < tv a b c d) (x : Pos) : Pos :=
  ⟨tv (x.val • a) (x.val • b) (x.val • c) (x.val • d), by
    rw [scale_tv, abs_of_pos x.property]
    exact mul_pos (pow_pos x.property _) hv⟩

/-- The exact area scaling law gives constant elasticity two at every positive scale. -/
theorem area_hasD (a b c : Point) (ha : 0 < area a b c) :
    ∀ x, HasD geometric geometric (surface a b c ha) (geometric 2) x := by
  -- Use the positive initial area as the coefficient of the square law.
  apply (elasticity_iff_power _ _).mpr
  refine ⟨_, ha, fun x => ?_⟩
  simp [surface, scale_area, mul_comm]

/-- The volume of the scaled tetrahedron has constant elasticity three when the initial volume
is positive. -/
theorem volume_hasD (a b c d : Point) (hv : 0 < tv a b c d) :
    ∀ x, HasD geometric geometric (solid a b c d hv) (geometric 3) x := by
  -- Positive dilations remove the absolute value in the volume formula.
  apply (elasticity_iff_power _ _).mpr
  refine ⟨_, hv, fun x => ?_⟩
  simp only [solid]
  rw [scale_tv, abs_of_pos x.property, mul_comm]
  -- For positive bases the real exponent three agrees with the ordinary cube.
  exact congrArg (fun t => tv a b c d * t) (by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast x.val 3).symm)

/-- Evaluate the chosen extension on the real line. Only x > 0 is used as log input. -/
def shell (x : ℝ) : Pos := ⟨10*x^2 + 2, by positivity⟩

/-- At each positive integer the polynomial agrees with the number of sites on the lattice
shell. -/
theorem shell_lattice {n : ℕ} (hn : 0 < n) :
    (shell n).val = ((Synergetics.Lattice.shell n).ncard : ℝ) := by
  rw [Synergetics.Lattice.shell_count hn]
  simp [shell]

/-- The center contains one site, while substitution of zero into the polynomial gives two. -/
theorem center_exception :
    (shell 0).val = 2 ∧ (Synergetics.Lattice.shell 0).ncard = 1 := by
  simp [shell, Synergetics.Lattice.shell_zero]

/-- The ratio of input times slope to output measures the relative change of the shell
polynomial. -/
def elasticity (x : ℝ) : ℝ := 20*x^2 / (10*x^2 + 2)

/-- At positive inputs the bigeometric derivative encodes the polynomial's elasticity by
exponentiation. -/
theorem shell_hasD (a : Pos) :
    HasD geometric geometric (onPos shell) (geometric (elasticity a.val)) a := by
  -- First compute the ordinary slope, twenty times the radius.
  have hd : HasDerivAt (fun x => (shell x).val) (20*a.val) a.val := by
    convert (((hasDerivAt_id' a.val).pow 2).const_mul 10).add_const 2 using 1
    simp [shell]
    ring
  -- Convert to log coordinates by multiplying by the input and dividing by the output.
  have h := hasD_bigeometric (f := shell) (a := a) hd
  rwa [show a.val * (20 * a.val) / (shell a.val).val = elasticity a.val by
    simp only [elasticity, shell]; ring] at h

/-- Taking the logarithm recovers the real slope measured in logarithmic coordinates. -/
theorem shell_decoded (a : Pos) :
    log (D geometric geometric (onPos shell) a).val = elasticity a.val := by
  rw [(shell_hasD a).D_eq, geometric_apply, log_exp]

/-- Subtracting the elasticity from two leaves a constant numerator over the shell polynomial. -/
theorem deficit (x : ℝ) : 2 - elasticity x = 4 / (10*x^2 + 2) := by
  unfold elasticity
  field_simp <;> ring

/-- At positive radii both the elasticity and its gap below two are positive. -/
theorem elasticity_range {x : ℝ} (hx : 0 < x) :
    0 < elasticity x ∧ elasticity x < 2 := by
  refine ⟨by unfold elasticity; positivity, sub_pos.mp ?_⟩
  rw [deficit]
  positivity

/-- The gap decreases as a positive radius grows, so the elasticity strictly increases. -/
theorem elasticity_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    elasticity x < elasticity y := by
  -- Positive ordered radii have ordered squares. A larger denominator decreases a positive
  -- ratio.
  have h : 4 / (10*y^2 + 2) < (4 : ℝ) / (10*x^2 + 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by nlinarith [sq_lt_sq' (by linarith : -y < x) hxy])
  -- Subtracting the gaps from two reverses their order.
  rw [← deficit, ← deficit] at h
  linarith

/-- A positive power law with fixed exponent would have equal elasticities at one and two. -/
theorem shell_not_power :
    ¬ ∃ p C : ℝ, 0 < C ∧ ∀ a : Pos, (onPos shell a).val = C * a.val ^ p := by
  rintro ⟨p, C, hc, hp⟩
  -- A power law would force the logarithmic slope to be constant by uniqueness of derivatives.
  have h := (elasticity_iff_power (onPos shell) p).mpr ⟨C, hc, hp⟩
  have he (x : Pos) := geometric.injective ((shell_hasD x).unique (h x))
  -- The distinct values at one and two contradict that constancy.
  have h1 : elasticity 1 = p := he ⟨1, by norm_num⟩
  have h2 : elasticity 2 = p := he ⟨2, by norm_num⟩
  exact (elasticity_strict (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2)).ne
    (h1.trans h2.symm)

/-- The denominator of the gap grows without bound, forcing the elasticity to approach two. -/
theorem elasticity_limit : Tendsto elasticity atTop (𝓝 2) := by
  -- The quadratic term alone tends to infinity and bounds the denominator from below.
  have h : Tendsto (fun x : ℝ => 10*x^2 + 2) atTop atTop := by
    refine tendsto_atTop_mono (f := fun x : ℝ => 10*x^2) (fun x => by exact le_add_of_nonneg_right (by norm_num)) ?_
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num)
  -- Four over this denominator tends to zero. Subtract it from two to recover the elasticity.
  have t := (tendsto_const_nhds (x := (2:ℝ))).sub (h.const_div_atTop 4)
  rw [sub_zero] at t
  exact t.congr (fun x => by rw [← deficit]; ring)

/-- True, adjacent, integer shells. No derivative of a cardinality is assumed. -/
def count (n : ℕ) : ℝ := (Synergetics.Lattice.shell n).ncard

/-- Compare adjacent shell counts by dividing their log change by the log change in radius. -/
def secant (n : ℕ) : ℝ :=
  (log (count (n+1)) - log (count n)) / (log (n+1 : ℝ) - log n)

/-- At a positive integer the log slope to the next shell lies above the starting elasticity and
below two. -/
theorem secant_bounds {n : ℕ} (hn : 0 < n) :
    elasticity n < secant n ∧ secant n < 2 := by
  -- Both consecutive radii are positive, so their logs preserve strict order.
  let a : Pos := ⟨n, by exact_mod_cast hn⟩
  let b : Pos := ⟨↑(n+1 : ℕ), by positivity⟩
  have hab : GK.lt geometric a b :=
    log_lt_log a.property (by dsimp [a, b]; norm_num)
  -- Differentiability at every positive input gives continuity of the curve in log
  -- coordinates.
  have hc : Continuous (coord geometric geometric (onPos shell)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h := (shell_hasD (geometric t)).contAt
    simpa only [ContAt, Equiv.symm_apply_apply] using h
  -- The mean value theorem supplies an interior point with the desired slope.
  obtain ⟨c, hca, _, h⟩ := GK.mean_value hab hc.continuousOn
    (fun x _ _ => (shell_hasD x).diffAt)
  -- Decode the gradient and use uniqueness to identify it with the elasticity at that point.
  have hval := congrArg geometric.symm (h.unique (shell_hasD c))
  rw [gradient, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hval
  change (log (shell ↑(n+1 : ℕ)).val - log (shell n).val) /
    (log ↑(n+1 : ℕ) - log n) = elasticity c.val at hval
  -- Replace only the endpoints with lattice counts. The interior point need not be an integer.
  rw [shell_lattice (Nat.succ_pos _), shell_lattice hn, Nat.cast_add, Nat.cast_one] at hval
  have heq : secant n = elasticity c.val := hval
  rw [heq]
  -- Strict increase gives the lower bound. The positive gap at the interior point gives the
  -- upper bound.
  exact ⟨elasticity_strict a.property ((log_lt_log_iff a.property c.property).mp hca),
    (elasticity_range c.property).2⟩

/-- As the integer radius grows, the lower and upper bounds on the log slope both approach two. -/
theorem secant_limit : Tendsto secant atTop (𝓝 2) := by
  exact (elasticity_limit.comp tendsto_natCast_atTop_atTop).squeeze' tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun _ hn => (secant_bounds hn).1.le)
    ((eventually_gt_atTop 0).mono fun _ hn => (secant_bounds hn).2.le)

end CrossMath.Frequency
