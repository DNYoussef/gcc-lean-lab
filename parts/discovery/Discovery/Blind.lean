import Discovery.Ring
import Discovery.Faults

/-! Distinguishing a blind observable from a blind experiment.
The first obstruction holds for arbitrary angles but only slope data.
The second obstruction is a conjugacy of entire trajectories.

What is proved, in plain words. The model is `Discovery.Ring`: four phase oscillators on a
ring: the velocity of each phase is K times the sum of the sines of its two neighbours' phase
differences. The observed record is the
squared coherence Q of the four phases. States B (alternating) and C (adjacent pairs) and
the quarter-turn state A are the three candidate configurations of that file.
* `slopes_collide`: after advancing site 1 by any angle u, the initial slope of Q in state B
  is exactly twice that in state C (`one_B`, `one_C`). With K > 0 and an unknown constant
  positive gain, the two slope records collide for every relative tolerance eps >= 0 and every
  erasure and corruption budget; gain 2 on the C side makes the records agree without using
  either budget. The observable "slope" is blind to B versus C when the gain is unknown.
* `quarter_turn_blind`: after a 90 degree pulse, states A and C admit exactly the same Q
  records on any set of observation times, at the same K. This is a blind experiment: no
  finer reading of Q can separate them. The reason is a symmetry.
  The map x -> 3 pi/2 - x on phases, combined with
  exchanging the sites in the pairs (1,3) and (2,4), sends solutions of the ring equations
  to solutions (`flip_flow`) and leaves Q unchanged (`flip_Q`), and it carries the
  initial phases of A to those of C.

Idea of the argument. The slope result is a collision lemma from `Discovery.Faults`: with
nothing trimmed, two data sets that are proportional are confusable. The second is a direct
symmetry check: reflect all phases, relabel the sites, and compare derivatives (the velocity
is odd under the reflection, `flip_vel`).

Comparison with the literature. The statements concern a specific four-site model and a
specific record, and the sources consulted did not provide either blindness statement.
The symmetry used is the ordinary reflection of phases combined with a rotation of
the ring by half a turn: for sine coupling, theta -> c - theta maps solutions to solutions for
any constant c, which `flip_flow` checks directly. We cite no source for this symmetry, and no
published proof of these particular blindness statements was read.

Scope. The trajectory result allows any set S of observation times. The curves have the
specified phases at time zero whether or not zero belongs to S. At every time in S their
ordinary derivatives satisfy the ring equations and the record equals Q. The results say
nothing about records that use anything other than Q. -/
noncomputable section
open Real Finset
namespace Discovery.Ring

/-- Slope data cannot separate states B and C. For any finite index set of pulse angles
u i, any K > 0, any tolerance eps >= 0 and any budgets e, t of erased and corrupted
readings, the slope records of B (`one_B`: K sin(u)^2/2) and C (`one_C`: K sin(u)^2/4) form a
`Collision`: one received record explains both, with unknown gain 2 on the C side. -/
theorem slopes_collide {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ)
    {K ε : ℝ} (hk : 0 < K) (he : 0 ≤ ε) (e t : ℕ) :
    Collision s (fun i => slope K (u i) π 0 π)
      (fun i => slope K (u i) 0 π π) ε e t := by
  simp only [one_B,one_C]
  -- Delete at most e + 2t positions: the erasures are shared, and each explanation can mark up
  -- to t other positions corrupt. On the remaining positions one record must agree with both
  -- predictions within the relative tolerance, with one positive gain on the C prediction
  -- (`collision_iff_trim`).
  rw [collision_iff_trim he (fun _ _ => by positivity) (fun _ _ => by positivity)]
  -- Delete nothing. Two proportional data sets are confusable (`proportional`), here with
  -- gain c = 2, because K sin(u)^2/2 = 2 * (K sin(u)^2/4) at every index.
  refine ⟨∅,by simp,proportional he (fun _ _ => by positivity) (show 0 < (2:ℝ) by norm_num) ?_⟩
  intro i _
  ring

/-- The phase reflection x -> 3 pi/2 - x. Combined with the site permutation
(1, 2, 3, 4) -> (3, 4, 1, 2), it sends the quarter-turn state after the 90 degree site-1
pulse to the adjacent-pairs state after the same pulse (see `quarter_turn_blind`). -/
def flipPhase (x : ℝ) : ℝ := (π+π/2)-x

/-- The velocity is odd under reflection: reflecting all three phases negates it, because
every phase difference changes sign and sin is odd. -/
theorem flip_vel (K a b d : ℝ) :
    vel K (flipPhase a) (flipPhase b) (flipPhase d) = -vel K a b d := by
  unfold vel flipPhase
  rw [show π+π/2-b-(π+π/2-a) = -(b-a) by ring,
      show π+π/2-d-(π+π/2-a) = -(d-a) by ring,sin_neg,sin_neg]
  ring

/-- The squared coherence is unchanged by the reflection together with the relabelling
(a, b, c, d) -> (c, d, a, b). Reflection turns (cos x, sin x) into (-sin x, -cos x), so the
sums X and Y are swapped and negated, and X^2 + Y^2 is unchanged. -/
theorem flip_Q (a b c d : ℝ) :
    Q (flipPhase c) (flipPhase d) (flipPhase a) (flipPhase b) = Q a b c d := by
  simp only [Q,X,Y,flipPhase,sin_sub,cos_sub,sin_add,cos_add,sin_pi,cos_pi,
    sin_pi_div_two,cos_pi_div_two]
  ring

/-- Reflection plus relabelling maps a solution to a solution. If (a, b, c, d) obey the ring
equations at time t, so do the curves (flip c, flip d, flip a, flip b): in the new labelling
site 1 sits where site 3 was, and the ring neighbours are preserved. The derivative of
const - x is minus that of x, and `flip_vel` shows the right side changes sign too. -/
theorem flip_flow {K t : ℝ} {a b c d : ℝ → ℝ} (f : FlowAt K a b c d t) :
    FlowAt K (flipPhase ∘ c) (flipPhase ∘ d) (flipPhase ∘ a) (flipPhase ∘ b) t := by
  -- Four equations of motion to check, one per site; rewrite the velocities with `flip_vel`.
  -- Each remaining goal is the derivative of 3pi/2 minus a known curve.
  constructor <;> simp only [Function.comp_apply,flip_vel]
  · exact f.C.const_sub _
  · exact f.D.const_sub _
  · exact f.A.const_sub _
  · exact f.B.const_sub _

/-- `Trace K S w x y z record` holds when there exist curves with the specified values (w, x, y,
z) at time zero that satisfy the equations of motion and reproduce the record at every time in
the set S. S can be any set of reals; existence of the curves is part of the predicate. -/
def Trace (K : ℝ) (S : Set ℝ) (w x y z : ℝ) (record : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ → ℝ, a 0 = w ∧ b 0 = x ∧ c 0 = y ∧ d 0 = z ∧
    ∀ t ∈ S, FlowAt K a b c d t ∧ record t = Q (a t) (b t) (c t) (d t)

/-- Traces are carried across the reflection with the record unchanged: if the initial phases
(w, x, y, z) can produce the record, so can (flip y, flip z, flip w, flip x), by `flip_flow`
and `flip_Q`. -/
theorem flip_trace {K w x y z : ℝ} {S : Set ℝ} {record : ℝ → ℝ}
    (H : Trace K S w x y z record) :
    Trace K S (flipPhase y) (flipPhase z) (flipPhase w) (flipPhase x) record := by
  obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl,h⟩ := H
  refine ⟨flipPhase ∘ c,flipPhase ∘ d,flipPhase ∘ a,flipPhase ∘ b,rfl,rfl,rfl,rfl,?_⟩
  intro t ht
  obtain ⟨f,g⟩ := h t ht
  exact ⟨flip_flow f,g.trans (flip_Q _ _ _ _).symm⟩

/-- At 90° no amount of time resolution on squared coherence alone
separates A and C. Both directions preserve the very same record and K.
Precisely: for every K, every set S of observation times and every record, the initial
phases (pi/2, pi/2, pi, 3 pi/2) (state A pulsed to 90 degrees) can produce the record if and
only if (pi/2, 0, pi, pi) (state C pulsed to 90 degrees) can. The proof applies `flip_trace`
in each direction: reflect every phase, then move the last two entries to the front. Each
witness for one state is turned into a witness for the other. -/
theorem quarter_turn_blind (K : ℝ) (S : Set ℝ) (record : ℝ → ℝ) :
    Trace K S (π/2) (π/2) π (π+π/2) record ↔ Trace K S (π/2) 0 π π record := by
  -- The four reflected initial phases: pi/2 -> pi, pi -> pi/2, 3pi/2 -> 0, 0 -> 3pi/2.
  have a : flipPhase (π/2) = π := by unfold flipPhase; ring
  have b : flipPhase π = π/2 := by unfold flipPhase; ring
  have c : flipPhase (π+π/2) = 0 := by unfold flipPhase; ring
  have d : flipPhase 0 = π+π/2 := by unfold flipPhase; ring
  constructor <;> intro h <;> simpa only [a,b,c,d] using flip_trace h
end Discovery.Ring
