import CrossMath.Frequency
import CrossMath.Rigidity
import CrossMath.Ratios

/-!
# What log slopes measure on triangular and quadrilateral meshes

Let V,E,T,Q count vertices, edges, triangles and squares. The quantity
2E-3T-4Q counts boundary edges if each edge belongs to one or two faces.
The algebraic formula holds whether or not these incidences are realized.

The frequency is one more than the mesh index. At frequency one there are just the original
vertices. At higher frequencies each edge contributes its interior points, and each face
contributes a triangular or square grid of interior points. Collect those four terms in
`mesh_polynomial`. The constant is the alternating count of cells. A geometric interpretation
needs actual incidences.

For convex polyhedra with triangles and squares, equations (21)-(22) of [TeoSloane1985] give the
same closed formula with constant two. Fuller's two examples in Section 223.21(d) of
[FullerShells1997] have equal counts at every positive frequency. In `icosa_ve` the volumes in
equal-edge tetrahedral units still differ. Compare the icosahedral volume in [Gray2007] with
Fuller's table. For actual lattice shells `fcc_doubling` starts at radius one, as in
[ConwaySloane1997]. The origin is one site.

The log of a bigeometric derivative gives elasticity [KaymakYalcin2023]. Local agreement
[EbnerEtAl2019] lets us use that formula wherever the quadratic is positive at a positive input.
With no linear term, `read_topology` recovers the constant from the value and elasticity
together. Integer samples alone allow other smooth interpolants. Compare `three_counts` with
quadratic interpolation [LauRobson2020].

Finally `rigidity_response` applies this calculation to a quadratic with parameter `f`.
First-order rigidity is a separate hypothesis, in the setting of [Whiteley2004]. The rank
conclusion uses it along with the Euler and incidence assumptions.

References
[TeoSloane1985] B. K. Teo and N. J. A. Sloane, Magic Numbers in Polygonal and Polyhedral
Clusters, Inorganic Chemistry 24, 4545-4558, 1985, doi:10.1021/ic00220a025.
[FullerShells1997] R. Buckminster Fuller with E. J. Applewhite, Synergetics, Explorations in the
Geometry of Thinking, Estate electronic edition, 1997.
[ConwaySloane1997] J. H. Conway and N. J. A. Sloane, Low-dimensional lattices. VII. Coordination
sequences, Proc. R. Soc. Lond. A 453, 1997, doi:10.1098/rspa.1997.0126.
[KaymakYalcin2023] S. Kaymak and N. Yalcin, On Bigeometric Laplace Integral Transform, Journal
of the Institute of Science and Technology 13(3), 2023, doi:10.21597/jist.1283580.
[Whiteley2004] W. Whiteley, Rigidity and Scene Analysis, Handbook of Discrete and Computational
Geometry, 2nd ed., Ch. 60, CRC Press, 2004, isbn:1584883014.
[Gray2007] R. W. Gray, Icosahedron, Encyclopedia Polyhedra, 2007.
[LauRobson2020] K. Lau and W. Robson, Mathlib.LinearAlgebra.Lagrange, Mathlib4, file copyright
year, 2020.
[EbnerEtAl2019] G. Ebner and S. Gouezel, Mathlib.Analysis.Calculus.Deriv.Basic, Mathlib4, file
copyright year, 2019.
-/
noncomputable section
namespace CrossMath.Euler
open GK Synergetics Filter Topology

/-- Vertices minus edges plus faces, computed over the reals to allow a negative result. -/
def chi (V E T Q : ℕ) : ℝ := (V:ℝ)-E+T+Q
/-- Each triangle contributes one half and each square one to the leading coefficient. -/
def bulk (T Q : ℕ) : ℝ := (T:ℝ)/2 + Q
/-- Half the boundary edge count when each edge belongs to one or two faces. -/
def rim (E T Q : ℕ) : ℝ := (E:ℝ) - 3*T/2 - 2*Q
/-- The real quadratic used to interpolate the frequency counts. -/
def curve (A B C x : ℝ) := A*x^2 + B*x + C
/-- Elasticity of the quadratic wherever it is positive at a positive input. -/
def slope (A B C x : ℝ) := x*(2*A*x+B)/curve A B C x

/-- The labeled vertex, edge and face contributions form a quadratic in the frequency. -/
theorem mesh_polynomial (V E T Q k : ℕ) :
    (Fintype.card (Shells.Mesh V E T Q k) : ℝ) =
      curve (bulk T Q) (rim E T Q) (chi V E T Q) ((k:ℝ)+1) := by
  have h : 2*(k.choose 2 : ℝ) = (k:ℝ)*k-k := by
    have hh : 2*k.choose 2 + k = k*k := by nlinarith [twice_choose_two k]
    exact eq_sub_of_add_eq (by exact_mod_cast hh)
  rw [Shells.mesh_count]
  push_cast
  -- Switching from interior edge points to edge segments puts the alternating count in the
  -- constant term.
  unfold curve bulk rim chi
  linear_combination (T:ℝ)/2*h

/-- Balancing all face incidences against two copies of each edge removes the linear term. -/
theorem closed {E T Q : ℕ} (h : 2*E = 3*T + 4*Q) : rim E T Q = 0 := by
  have hh : 2*(E:ℝ) = 3*T+4*Q := by exact_mod_cast h
  unfold rim
  linarith

/-- Keep each strictly positive output and use one for every other value. -/
def positive (f : ℝ → ℝ) (t : ℝ) : Pos :=
  if h : 0 < f t then ⟨f t,h⟩ else ⟨1,one_pos⟩

/-- At a positive output the extension keeps the function value. -/
theorem value {f : ℝ → ℝ} {t : ℝ} (h : 0 < f t) : (positive f t).val = f t := by
  simp [positive,h]

/-- A positive value and differentiability suffice to use the bigeometric derivative locally. -/
theorem local_hasD {f : ℝ → ℝ} {d : ℝ} {a : Pos}
    (h : HasDerivAt f d a.val) (hp : 0 < f a.val) :
    HasD geometric geometric (onPos (positive f)) (geometric (a.val*d / f a.val)) a := by
  -- Continuity keeps the original function positive nearby, so the fallback cannot affect the
  -- derivative.
  have he : (fun x => (positive f x).val) =ᶠ[𝓝 a.val] f := by
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with x hx
    exact value hx
  simpa only [value hp] using hasD_bigeometric (f := positive f) (a := a)
    (h.congr_of_eventuallyEq he)

/-- Taking the ordinary logarithm of the bigeometric derivative yields the quadratic's
elasticity. -/
theorem decoded {A B C : ℝ} {a : Pos} (h : 0 < curve A B C a.val) :
    Real.log (D geometric geometric (onPos (positive (curve A B C))) a).val =
      slope A B C a.val := by
  have hd : HasDerivAt (curve A B C) (2*A*a.val+B) a.val := by
    convert ((((hasDerivAt_id' a.val).pow 2).const_mul A).add
      ((hasDerivAt_id' a.val).const_mul B)).add_const C using 1
    simp
    ring
  rw [(local_hasD hd h).D_eq, geometric_apply, Real.log_exp]
  rfl

/-- Multiplying by the positive value cancels the denominator and removes the quadratic term. -/
theorem defect {A B C x : ℝ} (h : 0 < curve A B C x) :
    curve A B C x * (2 - slope A B C x) = B*x + 2*C := by
  rw [slope, mul_sub, mul_div_cancel₀ _ h.ne']
  unfold curve
  ring

/-- With zero linear coefficient, half the value times the shortfall of elasticity from two
gives the constant. -/
theorem read_topology {A C : ℝ} {a : Pos} (h : 0 < curve A 0 C a.val) :
    curve A 0 C a.val * (2 - Real.log (D geometric geometric
      (onPos (positive (curve A 0 C))) a).val) / 2 = C := by
  rw [decoded h, defect h]
  ring

/-- At a positive value of the even quadratic, the constant's sign determines which side of two
the slope occupies. -/
theorem sign {A C x : ℝ} (h : 0 < curve A 0 C x) :
    (slope A 0 C x < 2 ↔ 0 < C) ∧ (slope A 0 C x = 2 ↔ C = 0) ∧
    (2 < slope A 0 C x ↔ C < 0) := by
  -- The curve value is positive. Multiplication by it preserves the direction of every
  -- inequality.
  have e := defect h
  rw [zero_mul, zero_add] at e
  constructor
  · rw [← mul_lt_mul_iff_of_pos_left h]
    constructor <;> intro q <;> linarith
  constructor
  · rw [← mul_right_inj' h.ne']
    constructor <;> intro q <;> linarith
  · rw [← mul_lt_mul_iff_of_pos_left h]
    constructor <;> intro q <;> linarith

/-- Three mesh counts recover the alternating cell count without choosing a smooth extension. -/
theorem three_counts (V E T Q : ℕ) :
    3 * (Fintype.card (Shells.Mesh V E T Q 0) : ℝ) -
    3 * (Fintype.card (Shells.Mesh V E T Q 1) : ℝ) +
        (Fintype.card (Shells.Mesh V E T Q 2) : ℝ) = chi V E T Q := by
  -- Evaluation at zero has weights three, minus three and one on the samples at one, two and
  -- three.
  simp only [mesh_polynomial, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, curve]
  ring

/-- Under incidence balance, comparing a frequency with its double isolates three copies of the
alternating count. -/
theorem two_counts {V E T Q : ℕ} (h : 2*E = 3*T+4*Q) (n : ℕ) :
    4 * (Fintype.card (Shells.Mesh V E T Q n) : ℝ) -
        (Fintype.card (Shells.Mesh V E T Q (2*n+1)) : ℝ) = 3*chi V E T Q := by
  rw [mesh_polynomial, mesh_polynomial, closed h]
  push_cast
  unfold curve
  ring

/-- For a positive FCC shell radius, quadrupling the count exceeds the count at twice the radius
by six. -/
theorem fcc_doubling (n : ℕ) (hn : 0 < n) :
    4 * (Lattice.shell n).ncard = (Lattice.shell (2*n)).ncard + 6 := by
  rw [Lattice.shell_count hn, Lattice.shell_count (by omega : 0 < 2*n)]
  ring

/-- The chosen positive shell curve gives the alternating count of the cuboctahedron. -/
theorem fcc_derivative (a : Pos) :
    (Frequency.shell a.val).val *
      (2 - Real.log (D geometric geometric (onPos Frequency.shell) a).val) / 2 = chi 12 24 8 6 := by
  rw [Frequency.shell_decoded, Frequency.deficit]
  simp only [Frequency.shell, chi]
  push_cast
  rw [mul_div_cancel₀ _ (by positivity : 10*a.val^2+2 ≠ 0)]
  norm_num

/-- The two labeled meshes agree in size even though the underlying solids have unequal relative
volumes. -/
theorem icosa_ve (k : ℕ) :
    Fintype.card (Shells.Icosa k) = Fintype.card (Shells.VE k) ∧
    relativeVolume Icosa.solid ≠ relativeVolume Solids.ve := by
  refine ⟨(Shells.icosa_count k).trans (Shells.ve_count k).symm, ?_⟩
  rw [Solids.ve_volume]
  simpa using Obstruction.ratio_irrational.ne_nat 20

open Rigidity Module LinearMap

/-- Under the given count and rigidity hypotheses, the number of sites times the elasticity
at frequency one gives `f`. This parameter counts faces in the case of a triangulated sphere.
The rank of the rigidity map is three halves of `f`. -/
theorem rigidity_response {n m f : ℕ} (p : Sites n 3) (e : Bars n m)
    (hn : 0 < n) (euler : n + f = m + 2) (inc : 3*f ≤ 2*m) (hr : SpaceRigid p e) :
    let L := Real.log (D geometric geometric
      (onPos (positive (curve ((f:ℝ)/2) 0 2))) ⟨1,one_pos⟩).val
    (n:ℝ)*L = f ∧ (finrank ℝ (range (rigidity p e)) : ℝ) = 3/2 * n * L := by
  -- Incidence equality and the Euler equation give the value of the quadratic at one.
  -- Full row rank then identifies the rank with the number of bars.
  obtain ⟨h1,_,h2,_⟩ := rigid_sphere_counts p e euler inc hr
  have h3 : 2*(n:ℝ) = (f:ℝ)+4 := by exact_mod_cast (show 2*n = f+4 by omega)
  have h4 : 3*(f:ℝ) = 2*(m:ℝ) := by exact_mod_cast h1
  -- At frequency one the quadratic's value is the number of vertices, so division by that
  -- value is legitimate.
  have hv : curve ((f:ℝ)/2) 0 2 1 = n := by unfold curve; linarith
  have hp : 0 < curve ((f:ℝ)/2) 0 2 1 := hv.symm ▸ (by exact_mod_cast hn : (0:ℝ) < n)
  dsimp only
  rw [decoded (a := ⟨1,one_pos⟩) hp, slope, hv, h2]
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor <;> field_simp <;> linarith [congrArg (fun t : ℝ => t * (n:ℝ)) h4, h3, h4]

end CrossMath.Euler
