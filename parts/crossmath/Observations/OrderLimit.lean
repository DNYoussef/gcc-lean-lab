import Observations.Balance
import Observations.ContactOrder

/-!
# A local discriminant with prescribed order of approach

The readout uses the squared cubic as a dimensionless proxy.
No identification with a force or an eigenvalue is imposed here.
-/
noncomputable section
namespace Observations.Joint
open CrossMath CrossMath.Rigidity CrossMath.Struts Filter Topology Real Balance

def placement (k : ℕ) (c d : ℝ) := shift (direction k c d * d) (2*d) d

def diagnostic (k : ℕ) (a b t : ℝ) : ℝ :=
  let d := shape b t
  1 + weight a t * cubic (direction k 1 d * d) (2*d) d ^ 2

def effective (k : ℕ) (a b : ℝ) := a + (k+2:ℝ)*b

theorem scale_identity (k : ℕ) (a b t : ℝ) :
    diagnostic k a b t = Weak.signal (exp t) (exp (-(effective k a b)*t)) := by
  have hd : 0 < shape b t := exp_pos _
  unfold diagnostic
  dsimp only
  rw [prescribe k zero_le_one hd.le, one_mul, weight, Weak.signal, Weak.mean_eq,
      shape, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, mul_assoc, ← exp_add]
  unfold effective
  push_cast
  congr 3
  ring

theorem common_tangent {k : ℕ} (hk : 0 < k) (c : ℝ) :
    Tendsto (fun d => (placement k c d 0 0 - frame 0 0 0) / d)
      (𝓝[>] 0) (𝓝 (√(45/17))) := by
  apply ((tangent_limit hk c).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  change direction k c d = (direction k c d*d - 0)/d
  rw [sub_zero,mul_div_cancel_right₀ _ hd.ne']

theorem comparison (k : ℕ) (a b : ℝ) :
    (∀ t, SpaceRigid (placement k 1 (shape b t)) bars ∧
          ¬ SpaceRigid (placement k 0 (shape b t)) bars) ∧
    Tendsto (deriv (fun t => log (diagnostic k a b t))) atTop (𝓝 (Weak.peak (effective k a b))) ∧
    Tendsto (Maslov.finiteSoft Finset.univ (Weak.powers (effective k a b)))
      (𝓝[>] 0) (𝓝 (Weak.peak (effective k a b))) := by
  refine ⟨?_, ?_, (Weak.limits _).1⟩
  · intro t
    have hp : 0 < shape b t := exp_pos _
    exact ⟨(branch k zero_le_one hp).mpr zero_lt_one,
      fun h => lt_irrefl _ ((branch k le_rfl hp).mp h)⟩
  · simp_rw [scale_identity]
    exact (Weak.limits (effective k a b)).2.congr
      (fun t => (Weak.actual_derivative _ t).deriv.symm)

theorem threshold (k : ℕ) {a b : ℝ} (h : effective k a b = 1) :
    Tendsto (diagnostic k a b) atTop (𝓝 11) := by
  apply Weak.critical.congr
  intro t
  rw [scale_identity,h]

end Observations.Joint
