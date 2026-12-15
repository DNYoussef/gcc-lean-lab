import CrossMath.Frequency
import CrossMath.Rigidity
import CrossMath.Ratios

/-!
# What log slopes measure on triangular and quadrilateral meshes

Let V,E,T,Q count vertices, edges, triangles and squares. The quantity
2E-3T-4Q counts boundary edges if each edge belongs to one or two faces.
The algebraic formula holds whether or not these incidences are realized.
-/
noncomputable section
namespace CrossMath.Euler
open GK Synergetics Filter Topology

def chi (V E T Q : ℕ) : ℝ := (V:ℝ)-E+T+Q
def bulk (T Q : ℕ) : ℝ := (T:ℝ)/2 + Q
def rim (E T Q : ℕ) : ℝ := (E:ℝ) - 3*T/2 - 2*Q
def curve (A B C x : ℝ) := A*x^2 + B*x + C
def slope (A B C x : ℝ) := x*(2*A*x+B)/curve A B C x

theorem mesh_polynomial (V E T Q k : ℕ) :
    (Fintype.card (Shells.Mesh V E T Q k) : ℝ) =
      curve (bulk T Q) (rim E T Q) (chi V E T Q) ((k:ℝ)+1) := by
  have h : 2*(k.choose 2 : ℝ) = (k:ℝ)*k-k := by
    have hh : 2*k.choose 2 + k = k*k := by nlinarith [twice_choose_two k]
    exact eq_sub_of_add_eq (by exact_mod_cast hh)
  rw [Shells.mesh_count]
  push_cast
  unfold curve bulk rim chi
  linear_combination (T:ℝ)/2*h

theorem closed {E T Q : ℕ} (h : 2*E = 3*T + 4*Q) : rim E T Q = 0 := by
  have hh : 2*(E:ℝ) = 3*T+4*Q := by exact_mod_cast h
  unfold rim
  linarith

/-- The fallback outside the positive region is never used to compute a derivative. -/
def positive (f : ℝ → ℝ) (t : ℝ) : Pos :=
  if h : 0 < f t then ⟨f t,h⟩ else ⟨1,one_pos⟩

theorem value {f : ℝ → ℝ} {t : ℝ} (h : 0 < f t) : (positive f t).val = f t := by
  simp [positive,h]

theorem local_hasD {f : ℝ → ℝ} {d : ℝ} {a : Pos}
    (h : HasDerivAt f d a.val) (hp : 0 < f a.val) :
    HasD geometric geometric (onPos (positive f)) (geometric (a.val*d / f a.val)) a := by
  have he : (fun x => (positive f x).val) =ᶠ[𝓝 a.val] f := by
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with x hx
    exact value hx
  simpa only [value hp] using hasD_bigeometric (f := positive f) (a := a)
    (h.congr_of_eventuallyEq he)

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

theorem defect {A B C x : ℝ} (h : 0 < curve A B C x) :
    curve A B C x * (2 - slope A B C x) = B*x + 2*C := by
  rw [slope, mul_sub, mul_div_cancel₀ _ h.ne']
  unfold curve
  ring

theorem read_topology {A C : ℝ} {a : Pos} (h : 0 < curve A 0 C a.val) :
    curve A 0 C a.val * (2 - Real.log (D geometric geometric
      (onPos (positive (curve A 0 C))) a).val) / 2 = C := by
  rw [decoded h, defect h]
  ring

theorem sign {A C x : ℝ} (h : 0 < curve A 0 C x) :
    (slope A 0 C x < 2 ↔ 0 < C) ∧ (slope A 0 C x = 2 ↔ C = 0) ∧
    (2 < slope A 0 C x ↔ C < 0) := by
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

/-- Topology can also be read off without choosing any smooth extension. -/
theorem three_counts (V E T Q : ℕ) :
    3 * (Fintype.card (Shells.Mesh V E T Q 0) : ℝ) -
    3 * (Fintype.card (Shells.Mesh V E T Q 1) : ℝ) +
        (Fintype.card (Shells.Mesh V E T Q 2) : ℝ) = chi V E T Q := by
  simp only [mesh_polynomial, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, curve]
  ring

theorem two_counts {V E T Q : ℕ} (h : 2*E = 3*T+4*Q) (n : ℕ) :
    4 * (Fintype.card (Shells.Mesh V E T Q n) : ℝ) -
        (Fintype.card (Shells.Mesh V E T Q (2*n+1)) : ℝ) = 3*chi V E T Q := by
  rw [mesh_polynomial, mesh_polynomial, closed h]
  push_cast
  unfold curve
  ring

theorem fcc_doubling (n : ℕ) (hn : 0 < n) :
    4 * (Lattice.shell n).ncard = (Lattice.shell (2*n)).ncard + 6 := by
  rw [Lattice.shell_count hn, Lattice.shell_count (by omega : 0 < 2*n)]
  ring

theorem fcc_derivative (a : Pos) :
    (Frequency.shell a.val).val *
      (2 - Real.log (D geometric geometric (onPos Frequency.shell) a).val) / 2 = chi 12 24 8 6 := by
  rw [Frequency.shell_decoded, Frequency.deficit]
  simp only [Frequency.shell, chi]
  push_cast
  rw [mul_div_cancel₀ _ (by positivity : 10*a.val^2+2 ≠ 0)]
  norm_num

theorem icosa_ve (k : ℕ) :
    Fintype.card (Shells.Icosa k) = Fintype.card (Shells.VE k) ∧
    relativeVolume Icosa.solid ≠ relativeVolume Solids.ve := by
  refine ⟨(Shells.icosa_count k).trans (Shells.ve_count k).symm, ?_⟩
  rw [Solids.ve_volume]
  simpa using Obstruction.ratio_irrational.ne_nat 20

open Rigidity Module LinearMap

/-- At the base frequency, vertex count times elasticity gives the number
of triangular faces. For a rigid spherical framework this recovers its rank.
The Euler, incidence and rigidity assumptions are independently visible. -/
theorem rigidity_response {n m f : ℕ} (p : Sites n 3) (e : Bars n m)
    (hn : 0 < n) (euler : n + f = m + 2) (inc : 3*f ≤ 2*m) (hr : SpaceRigid p e) :
    let L := Real.log (D geometric geometric
      (onPos (positive (curve ((f:ℝ)/2) 0 2))) ⟨1,one_pos⟩).val
    (n:ℝ)*L = f ∧ (finrank ℝ (range (rigidity p e)) : ℝ) = 3/2 * n * L := by
  obtain ⟨h1,_,h2,_⟩ := rigid_sphere_counts p e euler inc hr
  have h3 : 2*(n:ℝ) = (f:ℝ)+4 := by exact_mod_cast (show 2*n = f+4 by omega)
  have h4 : 3*(f:ℝ) = 2*(m:ℝ) := by exact_mod_cast h1
  have hv : curve ((f:ℝ)/2) 0 2 1 = n := by unfold curve; linarith
  have hp : 0 < curve ((f:ℝ)/2) 0 2 1 := hv.symm ▸ (by exact_mod_cast hn : (0:ℝ) < n)
  dsimp only
  rw [decoded (a := ⟨1,one_pos⟩) hp, slope, hv, h2]
  have hz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor <;> field_simp <;> linarith [congrArg (fun t : ℝ => t * (n:ℝ)) h4, h3, h4]

end CrossMath.Euler
