import Observations.Balance
import Observations.ContactOrder

/-!
# A local discriminant with prescribed order of approach

The readout uses the squared cubic as a dimensionless proxy.
No identification with a force or an eigenvalue is imposed here.

Only joint zero changes position. For k positive the first coordinate
has the same right derivative at zero for every real c, as shown in
`common_tangent`. The other displacements are twice d and d. The bar
lengths can change between placements. Rigidity is tested to first order
at each placement.

The pure condition of [WhiteWhiteley1983, Theorem 3.13 and Lemma 4.3]
explains the degree three at a five-valent joint in space. A curved
path can still make the cubic vanish to order k plus two. This uses the
contact convention of [EinEtAl2004, p. 1, footnote 1]. The higher order
condition in [Tachi2024, Definition 2] tests each bar's elongation.

For nonnegative d the path with c equal to one gives an exact power.
Squaring it and using the shell polynomial from [ConwaySloane1997,
p. 2374] yields `scale_identity`.
Write e for the effective exponent. The resulting three rates are zero,
two minus twice e, and minus twice e. Their coefficients are one, ten
and two. The largest rate gives both limits in `comparison`. Compare
[LitvinovShpiz2005, Theorem 1] for positive sums and
[WeisKnauf2012, Lemma 9 and (23)] for the diagonal log derivative.
At e equal to one the first two coefficients survive, giving eleven.

References
[WhiteWhiteley1983] N. L. White and W. Whiteley, The Algebraic Geometry of Stresses in
Frameworks, SIAM J. Algebraic Discrete Methods 4, 1983, doi:10.1137/0604049.
[EinEtAl2004] L. Ein, R. Lazarsfeld and M. Mustata, Contact Loci in Arc Spaces, preprint v4,
2004, arXiv:math/0303268v4.
[Tachi2024] T. Tachi, A Proper Definition of Higher Order Rigidity, preprint v1, 2024,
arXiv:2410.15541v1.
[ConwaySloane1997] J. H. Conway and N. J. A. Sloane, Low-dimensional lattices. VII. Coordination
sequences, Proc. R. Soc. Lond. A 453, 1997, doi:10.1098/rspa.1997.0126.
[LitvinovShpiz2005] G. L. Litvinov and G. B. Shpiz, The dequantization transform and generalized
Newton polytopes, preprint v2, 2005, arXiv:math-ph/0412090v2.
[WeisKnauf2012] S. Weis and A. Knauf, Entropy Distance: New Quantum Phenomena, preprint v3,
2012, arXiv:1007.5464v3.
-/
noncomputable section
namespace Observations.Joint
open CrossMath CrossMath.Rigidity CrossMath.Struts Filter Topology Real Balance

/-- Move one joint using the prescribed direction and displacement parameter d. -/
def placement (k : ℕ) (c d : ℝ) := shift (direction k c d * d) (2*d) d

/-- Add a unit baseline to the weighted square of the cubic on the path with c equal to one. -/
def diagnostic (k : ℕ) (a b t : ℝ) : ℝ :=
  let d := shape b t
  1 + weight a t * cubic (direction k 1 d * d) (2*d) d ^ 2

/-- Add the product of contact order (k + 2) and shape exponent b to cost exponent a. -/
def effective (k : ℕ) (a b : ℝ) := a + (k+2:ℝ)*b

/-- For any real exponents the statistic agrees exactly with the earlier scalar signal at a
rescaled input. -/
theorem scale_identity (k : ℕ) (a b t : ℝ) :
    diagnostic k a b t = Weak.signal (exp t) (exp (-(effective k a b)*t)) := by
  have hd : 0 < shape b t := exp_pos _
  unfold diagnostic
  dsimp only
  -- Apply the prescribed cubic value before squaring and combining the exponentials.
  rw [prescribe k zero_le_one hd.le, one_mul, weight, Weak.signal, Weak.mean_eq,
      shape, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, mul_assoc, ← exp_add]
  unfold effective
  push_cast
  congr 3
  ring

/-- For positive k the first coordinate displacement divided by d has the same limit from the
right for every c. -/
theorem common_tangent {k : ℕ} (hk : 0 < k) (c : ℝ) :
    Tendsto (fun d => (placement k c d 0 0 - frame 0 0 0) / d)
      (𝓝[>] 0) (𝓝 (√(45/17))) := by
  apply ((tangent_limit hk c).mono_left nhdsWithin_le_nhds).congr'
  -- On the right of zero division by the displacement parameter is valid.
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  change direction k c d = (direction k c d*d - 0)/d
  rw [sub_zero,mul_div_cancel_right₀ _ hd.ne']

/-- At every finite t the first branch is infinitesimally rigid and the second admits a
nontrivial infinitesimal flex. The log derivative and the soft maximum have the same limit. -/
theorem comparison (k : ℕ) (a b : ℝ) :
    (∀ t, SpaceRigid (placement k 1 (shape b t)) bars ∧
          ¬ SpaceRigid (placement k 0 (shape b t)) bars) ∧
    Tendsto (deriv (fun t => log (diagnostic k a b t))) atTop (𝓝 (Weak.peak (effective k a b))) ∧
    Tendsto (Maslov.finiteSoft Finset.univ (Weak.powers (effective k a b)))
      (𝓝[>] 0) (𝓝 (Weak.peak (effective k a b))) := by
  refine ⟨?_, ?_, (Weak.limits _).1⟩
  · intro t
    -- The shape stays positive at finite t even when b is zero or negative.
    have hp : 0 < shape b t := exp_pos _
    exact ⟨(branch k zero_le_one hp).mpr zero_lt_one,
      fun h => lt_irrefl _ ((branch k le_rfl hp).mp h)⟩
  -- Rewrite the whole function before taking the derivative.
  · simp_rw [scale_identity]
    exact (Weak.limits (effective k a b)).2.congr
      (fun t => (Weak.actual_derivative _ t).deriv.symm)

/-- At effective exponent one the statistic itself tends to eleven. -/
theorem threshold (k : ℕ) {a b : ℝ} (h : effective k a b = 1) :
    Tendsto (diagnostic k a b) atTop (𝓝 11) := by
  apply Weak.critical.congr
  intro t
  rw [scale_identity,h]

end Observations.Joint
