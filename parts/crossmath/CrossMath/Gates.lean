import CrossMath.Computation
import CrossMath.Logic

/-!
# A single-cell NOR observation with separated Rule 110 inputs

Two independent choices of ether phase lie outside a fixed strip of
14(n+1) cells. At 12(n+1)+4 ticks one cell is their NOR. The readout is
stable under arbitrary changes outside its finite backward light cone.
The final compiler uses external reinitialization for each gate.

The two inputs choose whether to introduce a moving boundary in a repeating background. With
both inputs true, the two boundaries disappear as in Figure 3.2 of [McIntosh2001]. With one
true, a single boundary reaches the probe. With both false the background keeps its offset. The
four cases give `collision`. Four ticks later only the last case lights the probe, which is the
truth table of NOR.

Section 2 of [Cook2009] analyzes spacing in a sustained simulation. Here `finite_gate` reads one
cell after a fixed time for each chosen separation. A change starts too far away to matter if it
would have to travel faster than one cell per tick. The result `tables` combines such reads by
preparing a separate tape for each call.

References
[McIntosh2001] H. V. McIntosh, Rule 110 as it Relates to the Presence of Gliders, Puebla,
revision of May 14, 2001.
[Cook2009] M. Cook, A Concrete View of Rule 110 Computation, EPTCS 1, 2009, arXiv:0906.3248.
-/
namespace CrossMath.Rule110

/-- Leave a fixed middle strip whose length is a whole number of background periods. -/
def width (n : ℕ) : ℤ := 14*((n:ℤ)+1)
/-- Place the observation site eight cells from the left edge per period of strip width. -/
def probe (n : ℕ) : ℤ := 8*((n:ℤ)+1)
/-- Allow twelve ticks per period for the two possible incoming boundaries. -/
def time (n : ℕ) : ℕ := 12*(n+1)

/-- Choose the background phase independently on each side of the common strip. -/
def input (n : ℕ) (a b : Bool) : Tape := fun i =>
  if i < 0 then (if a then ether i else ether (i+8))
  else if i < width n then ether (i+8)
  else if b then ether i else ether (i+8)

/-- Each input can change only its own side. The middle strip is independent of both. -/
theorem separated (n : ℕ) (a b c : Bool) :
    (∀ i, 0 ≤ i → input n a b i = input n c b i) ∧
    (∀ i, i < width n → input n a b i = input n a c i) := by
  constructor
  · intro i hi; simp [input,not_lt.mpr hi]
  · intro i hi; simp [input,hi]

/-- A shift by any multiple of fourteen preserves the repeating background. -/
private theorem periods (i k : ℤ) : ether (i+14*k) = ether i := by
  simp [ether, Int.add_mul_emod_self_left]

/-- Over the travel time, the background shift and the probe shift differ by whole periods. -/
private theorem bg (n : ℕ) : run (time n) ether = move (probe n) ether := by
  -- Background travel gives a shift of minus four per tick.
  rw [ether_travel]
  funext i
  simp only [move, probe, time, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  -- The two offsets differ by four whole periods for every period of strip width.
  rw [show i - -4 * (12 * ((n:ℤ)+1)) = i-8*(n+1)+14*(4*(n+1)) by ring, periods]

/-- Choosing only the right boundary places the left-moving glider at the right edge. -/
private theorem right_input (n : ℕ) : input n false true = move (width n) gliderB := by
  funext i
  -- Subtracting the entire width preserves either background phase.
  have e (j : ℤ) : ether (j-width n) = ether j := by
    simpa only [width, sub_eq_add_neg, mul_neg] using periods j (-((n:ℤ)+1))
  -- Move the origin of the splice to the right edge.
  change input n false true i = splice 8 0 (i-width n)
  rw [input, splice, add_zero, e, show i-width n+8=i+8-width n by omega, e]
  simp only [sub_lt_zero]
  -- Every negative site is still on the left side of this translated splice.
  by_cases h : i < 0
  · have h' : i < width n := by unfold width; omega
    simp [h,h']
  · simp [h]

/-- Record the tape relative to the probe after the travel time for each input pair. -/
def contact : Bool → Bool → Tape
  | true,true => ether
  | true,false => gliderA
  | false,true => gliderB
  | false,false => move (-8) ether

/-- All four input pairs reduce to the corresponding translated contact pattern. -/
theorem collision (n : ℕ) (a b : Bool) :
    run (time n) (input n a b) = move (probe n) (contact a b) := by
  cases a <;> cases b
  -- With no boundary the shifted background evolves as a translated copy of the original.
  · have h : input n false false = move (-8) ether := by
      funext i; simp [input,move]
    rw [h,run_move,bg,contact]
    funext i
    simp only [move,show i - -8 - probe n = i - probe n - -8 by omega]
  -- The right glider travels left by two sites per four ticks.
  · rw [right_input,run_move,contact]
    have hb := travels gliderB_step (3*(n+1))
    rw [show 4*(3*(n+1))=time n by unfold time; ring] at hb
    rw [hb]
    -- Subtract its displacement from the width to reach the probe.
    funext i
    simp only [move, width, probe, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    congr 1
    ring
  -- The left glider advances two sites per three ticks, arriving at the same position.
  · have h : input n true false = gliderA := by funext i; simp [input,gliderA,splice]
    rw [h,contact]
    have ha := travels gliderA_step (4*(n+1))
    rw [show 3*(4*(n+1)) = time n by unfold time; ring] at ha
    simpa [probe, ← mul_assoc] using ha
  -- Both boundaries give the pair whose annihilation time is one tick earlier than this
  -- observation.
  · have h : input n true true = pair n := by funext i; simp [input,pair,width]
    rw [h,contact,(annihilation n (time n)).mpr (by unfold time; omega),bg]

/-- Four more updates give a true bit exactly when both inputs are false. -/
theorem gate (n : ℕ) (a b : Bool) :
    run (4+time n) (input n a b) (probe n) = (!(a || b)) := by
  -- Translate the probe back to the origin and compute only four local updates on each
  -- pattern.
  rw [run_add,collision,run_move,move,sub_self]
  cases a <;> cases b <;> decide

/-- Keep the closed interval from which a signal could reach the probe in time and switch off
the rest. -/
def finiteInput (n : ℕ) (a b : Bool) : Tape := fun i =>
  if probe n - (↑(4+time n:ℕ):ℤ) ≤ i ∧ i ≤ probe n + (↑(4+time n:ℕ):ℤ)
    then input n a b i else false

/-- Run the finite input for the travel time plus four ticks and read one cell. -/
def observe (n : ℕ) (a b : Bool) := run (4+time n) (finiteInput n a b) (probe n)

/-- Truncating the initial data preserves NOR because the entire dependency interval is
retained. -/
theorem finite_gate (n : ℕ) (a b : Bool) : observe n a b = (!(a || b)) := by
  rw [observe, ← gate n a b]
  -- A radius of one per update bounds all possible dependencies by the retained interval.
  apply local_run
  intro j hl hr
  rw [finiteInput,if_pos ⟨hl,hr⟩]

/-- Composition at the level of input preparation, with a fresh run per NOR. -/
def evaluate {V : Type*} (n : ℕ) (ρ : V → Bool) : Form V → Bool
  | .blank => false
  | .var x => ρ x
  | .cut f => observe n (evaluate n ρ f) false
  | .juxt f g => observe n (observe n (evaluate n ρ f) (evaluate n ρ g)) false

/-- A NOR against false gives negation. Negating a NOR gives the disjunction used for
juxtaposition. -/
theorem logic {V : Type*} (n : ℕ) (ρ : V → Bool) (f : Form V) :
    evaluate n ρ f = Form.mark ρ f := by
  -- Induct on the expression, carrying the interpretation of each subexpression to its parent.
  induction f with
  | blank | var => rfl
  -- For a cut, evaluate the two possible inner values against false.
  | cut f ih => rw [evaluate,ih,finite_gate,Form.mark]; cases Form.mark ρ f <;> rfl
  | juxt f g ih jh =>
    -- Two fresh runs implement disjunction, which the four input pairs verify.
    rw [evaluate,ih,jh,finite_gate,finite_gate,Form.mark]
    cases Form.mark ρ f <;> cases Form.mark ρ g <;> rfl

/-- Assemble the expression for a finite truth table and evaluate its gates on fresh tapes. -/
theorem tables (n k : ℕ) (f : (Fin k → Bool) → Bool) (ρ : Fin k → Bool) :
    evaluate n ρ (Form.table k f) = f ρ := by rw [logic, Form.table_correct]

end CrossMath.Rule110
