import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Page 8 of the publication assessment, conditional on the pointwise
   scaled Hessian and projection inequality. No likelihood calculus here. -/
noncomputable section
namespace StrictFit
open InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace Real E]

def curvature (nu A : Real) (x u z : E) : Real :=
  (nu + inner Real x x) * (inner Real z z + A) -
    (inner Real x u + inner Real x z)^2

theorem remainder {K nu A : Real} (x u z : E) (hk : 0 < K) (hn : K <= nu)
    (hp : (inner Real x u)^2 <= K*A) :
    let w := HSMul.hSMul K z - HSMul.hSMul (inner Real x u) x
    inner Real w w <= K * curvature nu A x u z := by
  have ha : 0 <= A := by nlinarith [sq_nonneg (inner Real x u)]
  have hx : 0 <= inner Real x x := real_inner_self_nonneg
  have hz : 0 <= inner Real z z := real_inner_self_nonneg
  dsimp only [curvature]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x z]
  linarith only [mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hn)) (add_nonneg hz ha),
    mul_nonneg (add_nonneg hk.le hx) (sub_nonneg.mpr hp),
    mul_nonneg hk.le (sub_nonneg.mpr (real_inner_mul_inner_self_le x z))]

theorem scalar {V I : Type} [AddCommGroup V] [Module Real V] [Fintype I]
    (b : Module.Basis I Real V) (T : Module.End Real V) (a : I -> Real)
    (he : forall i, T (b i) = HSMul.hSMul (a i) (b i))
    (y : V) (c : Real) (hy : T y = HSMul.hSMul c y)
    (full : forall i, Not (b.repr y i = 0)) :
    forall v, T v = HSMul.hSMul c v := by
  classical
  have diag (i : I) : (b.coord i).comp T = HSMul.hSMul (a i) (b.coord i) := by
    apply b.ext
    intro j
    by_cases h : j = i
    all_goals simp [he, Module.Basis.coord_apply, h]
  have eq (i : I) : a i = c := by
    have h := DFunLike.congr_fun (diag i) y
    simp [hy, Module.Basis.coord_apply] at h
    exact (h.resolve_right (full i)).symm
  intro v
  apply b.ext_elem_iff.mpr
  intro i
  have h := DFunLike.congr_fun (diag i) v
  simpa [Module.Basis.coord_apply, eq] using h

def block (K : Real) (u : E) (B : Module.End Real E) : Module.End Real (Prod E Real) where
  toFun v := (HSMul.hSMul K (HSMul.hSMul v.2 u - HSMul.hSMul (2 : Real) (B v.1)),
    inner Real v.1 u)
  map_add' v w := by simp [add_smul, smul_add, inner_add_left, add_sub_add_comm]
  map_smul' t v := by
    simp [real_inner_smul_left, smul_sub, smul_smul, mul_comm t, mul_assoc]

theorem null_direction {I : Type} [Fintype I] {K nu : Real} (hk : 0 < K) (hn : K <= nu)
    (u : E) (B : Module.End Real E) (A : E -> Real)
    (X : Set E) (hp : forall x, X x -> (inner Real x u)^2 <= K * A x)
    (hz : forall x, X x ->
      curvature nu (A x) x u (u - HSMul.hSMul (2 : Real) (B x)) = 0)
    (b : Module.Basis I Real (Prod E Real)) (v : I -> E)
    (hb : forall i, b i = (v i, 1)) (hv : forall i, X (v i))
    (y : E) (hy : X y) (full : forall i, Not (b.repr (y, 1) i = 0)) :
    And (u = 0) (B = 0) := by
  have eigen (x : E) (hx : X x) :
      block K u B (x,1) = HSMul.hSMul (inner Real x u) (x, (1:Real)) := by
    have h := remainder x u (u - HSMul.hSMul (2 : Real) (B x)) hk hn (hp x hx)
    dsimp only at h
    rw [hz x hx, mul_zero] at h
    have he := sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm h real_inner_self_nonneg))
    exact Prod.ext (by simpa [block] using he) (by simp [block])
  have all := scalar b (block K u B) (fun i => inner Real (v i) u)
    (fun i => by rw [hb]; exact eigen _ (hv i)) (y,1) _ (eigen y hy) full
  have h := congrArg Prod.fst (all (0,1))
  simp [block, hk.ne'] at h
  subst u
  refine And.intro rfl ?_
  ext x
  have h := congrArg Prod.fst (all (x,0))
  simpa [block, hk.ne'] using h

/-- The sample need only contain one lifted basis and one point with full
    support in that basis. Positive weights may absorb the scale factors. -/
theorem positive {I J : Type} [Fintype I] [Fintype J]
    {K nu : Real} (hk : 0 < K) (hn : K <= nu)
    (u : E) (B : Module.End Real E) (A : E -> Real)
    (x : J -> E) (w : J -> Real) (hw : forall j, 0 < w j)
    (hp : forall j, (inner Real (x j) u)^2 <= K * A (x j))
    (b : Module.Basis I Real (Prod E Real)) (idx : I -> J)
    (hb : forall i, b i = (x (idx i), 1)) (k : J)
    (full : forall i, Not (b.repr (x k, 1) i = 0))
    (nonzero : Not (And (u = 0) (B = 0))) :
    0 < Finset.sum Finset.univ (fun j => w j *
      curvature nu (A (x j)) (x j) u (u - HSMul.hSMul (2 : Real) (B (x j)))) := by
  let f := fun j => curvature nu (A (x j)) (x j) u (u - HSMul.hSMul (2 : Real) (B (x j)))
  have nn (j : J) : 0 <= w j * f j := by
    apply mul_nonneg (hw j).le
    have h : 0 <= K * f j := le_trans real_inner_self_nonneg
      (remainder (x j) u (u - HSMul.hSMul (2 : Real) (B (x j))) hk hn (hp j))
    exact nonneg_of_mul_nonneg_right h hk
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => nn j))
  intro h
  have hz (j : J) : f j = 0 := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp h.symm j (Finset.mem_univ j)
    exact (mul_eq_zero.mp he).resolve_left (hw j).ne'
  apply nonzero
  apply null_direction hk hn u B A (Set.range x) _ _ b (fun i => x (idx i))
    hb (fun i => Set.mem_range_self _) (x k) (Set.mem_range_self _) full
  case _ =>
    intro y hy
    cases hy with
    | intro j hxy => subst y; exact hp j
  case _ =>
    intro y hy
    cases hy with
    | intro j hxy => subst y; exact hz j

end StrictFit
#print axioms StrictFit.positive
