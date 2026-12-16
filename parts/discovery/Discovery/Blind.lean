import Discovery.Ring
import Discovery.Faults

/-! Distinguishing a blind observable from a blind experiment.
The first obstruction holds for arbitrary angles but only slope data.
The second obstruction is a conjugacy of entire trajectories. -/
noncomputable section
open Real Finset
namespace Discovery.Ring

theorem slopes_collide {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ)
    {K ε : ℝ} (hk : 0 < K) (he : 0 ≤ ε) (e t : ℕ) :
    Collision s (fun i => slope K (u i) π 0 π)
      (fun i => slope K (u i) 0 π π) ε e t := by
  simp only [one_B,one_C]
  rw [collision_iff_trim he (fun _ _ => by positivity) (fun _ _ => by positivity)]
  refine ⟨∅,by simp,proportional he (fun _ _ => by positivity) (show 0 < (2:ℝ) by norm_num) ?_⟩
  intro i _
  ring

def flipPhase (x : ℝ) : ℝ := (π+π/2)-x

theorem flip_vel (K a b d : ℝ) :
    vel K (flipPhase a) (flipPhase b) (flipPhase d) = -vel K a b d := by
  unfold vel flipPhase
  rw [show π+π/2-b-(π+π/2-a) = -(b-a) by ring,
      show π+π/2-d-(π+π/2-a) = -(d-a) by ring,sin_neg,sin_neg]
  ring

theorem flip_Q (a b c d : ℝ) :
    Q (flipPhase c) (flipPhase d) (flipPhase a) (flipPhase b) = Q a b c d := by
  simp only [Q,X,Y,flipPhase,sin_sub,cos_sub,sin_add,cos_add,sin_pi,cos_pi,
    sin_pi_div_two,cos_pi_div_two]
  ring

theorem flip_flow {K t : ℝ} {a b c d : ℝ → ℝ} (f : FlowAt K a b c d t) :
    FlowAt K (flipPhase ∘ c) (flipPhase ∘ d) (flipPhase ∘ a) (flipPhase ∘ b) t := by
  constructor <;> simp only [Function.comp_apply,flip_vel]
  · exact f.C.const_sub _
  · exact f.D.const_sub _
  · exact f.A.const_sub _
  · exact f.B.const_sub _

/-- S is the interval on which the supplied curves obey the equations and
are observed. Existence of curves is part of the predicate. -/
def Trace (K : ℝ) (S : Set ℝ) (w x y z : ℝ) (record : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ → ℝ, a 0 = w ∧ b 0 = x ∧ c 0 = y ∧ d 0 = z ∧
    ∀ t ∈ S, FlowAt K a b c d t ∧ record t = Q (a t) (b t) (c t) (d t)

theorem flip_trace {K w x y z : ℝ} {S : Set ℝ} {record : ℝ → ℝ}
    (H : Trace K S w x y z record) :
    Trace K S (flipPhase y) (flipPhase z) (flipPhase w) (flipPhase x) record := by
  obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl,h⟩ := H
  refine ⟨flipPhase ∘ c,flipPhase ∘ d,flipPhase ∘ a,flipPhase ∘ b,rfl,rfl,rfl,rfl,?_⟩
  intro t ht
  obtain ⟨f,g⟩ := h t ht
  exact ⟨flip_flow f,g.trans (flip_Q _ _ _ _).symm⟩

/-- At 90° no amount of time resolution on squared coherence alone
separates A and C. Both directions preserve the very same record and K. -/
theorem quarter_turn_blind (K : ℝ) (S : Set ℝ) (record : ℝ → ℝ) :
    Trace K S (π/2) (π/2) π (π+π/2) record ↔ Trace K S (π/2) 0 π π record := by
  have a : flipPhase (π/2) = π := by unfold flipPhase; ring
  have b : flipPhase π = π/2 := by unfold flipPhase; ring
  have c : flipPhase (π+π/2) = 0 := by unfold flipPhase; ring
  have d : flipPhase 0 = π+π/2 := by unfold flipPhase; ring
  constructor <;> intro h <;> simpa only [a,b,c,d] using flip_trace h
end Discovery.Ring
