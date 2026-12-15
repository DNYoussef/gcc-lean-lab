import CrossMath.Computation
import CrossMath.Logic

/-!
# A single-cell NOR observation with separated Rule 110 inputs

Two independent choices of ether phase lie outside a fixed strip of
14(n+1) cells. At 12(n+1)+4 ticks one cell is their NOR. The readout is
stable under arbitrary changes outside its finite backward light cone.
The final compiler uses external reinitialization for each gate.
-/
namespace CrossMath.Rule110

def width (n : ℕ) : ℤ := 14*((n:ℤ)+1)
def probe (n : ℕ) : ℤ := 8*((n:ℤ)+1)
def time (n : ℕ) : ℕ := 12*(n+1)

def input (n : ℕ) (a b : Bool) : Tape := fun i =>
  if i < 0 then (if a then ether i else ether (i+8))
  else if i < width n then ether (i+8)
  else if b then ether i else ether (i+8)

theorem separated (n : ℕ) (a b c : Bool) :
    (∀ i, 0 ≤ i → input n a b i = input n c b i) ∧
    (∀ i, i < width n → input n a b i = input n a c i) := by
  constructor
  · intro i hi; simp [input,not_lt.mpr hi]
  · intro i hi; simp [input,hi]

private theorem periods (i k : ℤ) : ether (i+14*k) = ether i := by
  simp [ether, Int.add_mul_emod_self_left]

private theorem bg (n : ℕ) : run (time n) ether = move (probe n) ether := by
  rw [ether_travel]
  funext i
  simp only [move, probe, time, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show i - -4 * (12 * ((n:ℤ)+1)) = i-8*(n+1)+14*(4*(n+1)) by ring, periods]

private theorem right_input (n : ℕ) : input n false true = move (width n) gliderB := by
  funext i
  have e (j : ℤ) : ether (j-width n) = ether j := by
    simpa only [width, sub_eq_add_neg, mul_neg] using periods j (-((n:ℤ)+1))
  change input n false true i = splice 8 0 (i-width n)
  rw [input, splice, add_zero, e, show i-width n+8=i+8-width n by omega, e]
  simp only [sub_lt_zero]
  by_cases h : i < 0
  · have h' : i < width n := by unfold width; omega
    simp [h,h']
  · simp [h]

def contact : Bool → Bool → Tape
  | true,true => ether
  | true,false => gliderA
  | false,true => gliderB
  | false,false => move (-8) ether

theorem collision (n : ℕ) (a b : Bool) :
    run (time n) (input n a b) = move (probe n) (contact a b) := by
  cases a <;> cases b
  · have h : input n false false = move (-8) ether := by
      funext i; simp [input,move]
    rw [h,run_move,bg,contact]
    funext i
    simp only [move,show i - -8 - probe n = i - probe n - -8 by omega]
  · rw [right_input,run_move,contact]
    have hb := travels gliderB_step (3*(n+1))
    rw [show 4*(3*(n+1))=time n by unfold time; ring] at hb
    rw [hb]
    funext i
    simp only [move, width, probe, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    congr 1
    ring
  · have h : input n true false = gliderA := by funext i; simp [input,gliderA,splice]
    rw [h,contact]
    have ha := travels gliderA_step (4*(n+1))
    rw [show 3*(4*(n+1)) = time n by unfold time; ring] at ha
    simpa [probe, ← mul_assoc] using ha
  · have h : input n true true = pair n := by funext i; simp [input,pair,width]
    rw [h,contact,(annihilation n (time n)).mpr (by unfold time; omega),bg]

theorem gate (n : ℕ) (a b : Bool) :
    run (4+time n) (input n a b) (probe n) = (!(a || b)) := by
  rw [run_add,collision,run_move,move,sub_self]
  cases a <;> cases b <;> decide

def finiteInput (n : ℕ) (a b : Bool) : Tape := fun i =>
  if probe n - (↑(4+time n:ℕ):ℤ) ≤ i ∧ i ≤ probe n + (↑(4+time n:ℕ):ℤ)
    then input n a b i else false

def observe (n : ℕ) (a b : Bool) := run (4+time n) (finiteInput n a b) (probe n)

theorem finite_gate (n : ℕ) (a b : Bool) : observe n a b = (!(a || b)) := by
  rw [observe, ← gate n a b]
  apply local_run
  intro j hl hr
  rw [finiteInput,if_pos ⟨hl,hr⟩]

/-- Composition at the level of input preparation, with a fresh run per NOR. -/
def evaluate {V : Type*} (n : ℕ) (ρ : V → Bool) : Form V → Bool
  | .blank => false
  | .var x => ρ x
  | .cut f => observe n (evaluate n ρ f) false
  | .juxt f g => observe n (observe n (evaluate n ρ f) (evaluate n ρ g)) false

theorem logic {V : Type*} (n : ℕ) (ρ : V → Bool) (f : Form V) :
    evaluate n ρ f = Form.mark ρ f := by
  induction f with
  | blank | var => rfl
  | cut f ih => rw [evaluate,ih,finite_gate,Form.mark]; cases Form.mark ρ f <;> rfl
  | juxt f g ih jh =>
    rw [evaluate,ih,jh,finite_gate,finite_gate,Form.mark]
    cases Form.mark ρ f <;> cases Form.mark ρ g <;> rfl

theorem tables (n k : ℕ) (f : (Fin k → Bool) → Bool) (ρ : Fin k → Bool) :
    evaluate n ρ (Form.table k f) = f ρ := by rw [logic, Form.table_correct]

end CrossMath.Rule110
