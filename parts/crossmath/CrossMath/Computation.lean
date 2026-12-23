import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Creative telescoping and Rule 110

The two sections share a proof method. Local equations, checked at arbitrary
indices or exhaustively on finite interfaces, control an unbounded process.

* Petkovšek, Wilf and Zeilberger, *A=B* (1996), Ch. 7.
  https://sites.math.rutgers.edu/~zeilberg/AeqB.pdf#page=131
  Section 2.4, inputs 3 to 6, gives the worked rational certificate. Chapter 7 provides background.
  We synthesize an affine telescoping certificate from three samples, then check the identity
  for every index, including the two ends of the moving summation range.
* Cook, *Universality in Elementary Cellular Automata*, Complex Systems 15
  (2004), 1–40, especially §§2.1–2.2 and Figure 5 on p. 14.
  https://wpmedia.wolfram.com/sites/13/2018/02/15-1-1.pdf

For the sum of squared binomial coefficients the worked certificate is in [PetkovsekEtAl1996],
section 2.4, for equation (2.3.1). The book divides by the proposed answer. In `certificate` a
shift of the binomial index absorbs the rational factor, leaving integer equations even at the
boundaries. The three samples suggest a candidate. The identity at every index proves it.

Figure 5 of [Cook2004] lists the two glider motions. Tables 3.2 and 3.3 and Figure 3.2 of
[McIntosh2001] already describe their disappearance on collision. For the phases here,
`annihilation` gives equality with the evolving background from tick eleven plus twelve ticks
per extra period of separation. A finite strip check suffices because each cell reads only its
two neighbors and itself.

The block encoding follows [Cook2004], section 2.2. The theorem `transfer` assumes an
observation implementing each program cycle and an observed starting tape. The collision
calculation supplies neither assumption.

References
[PetkovsekEtAl1996] M. Petkovsek, H. S. Wilf and D. Zeilberger, A = B, A K Peters, 1996,
isbn:1568810636.
[Cook2004] M. Cook, Universality in Elementary Cellular Automata, Complex Systems 15, 2004,
doi:10.25088/ComplexSystems.15.1.1.
[McIntosh2001] H. V. McIntosh, Rule 110 as it Relates to the Presence of Gliders, Puebla,
revision of May 14, 2001.
-/

namespace CrossMath.WZ

open Finset

/-- A first-order recurrence with a telescoping right hand side. The range
grows by one each step. The proof keeps both boundary values of G. -/
theorem telescope {R : Type*} [CommRing R] (F G : ℕ → ℕ → R)
    (n : ℕ) (p q : R)
    (cert : ∀ k ≤ n + 1, p * F (n+1) k - q * F n k = G n (k+1) - G n k)
    (support : F n (n+1) = 0) :
    p * ∑ k ∈ range (n+2), F (n+1) k - q * ∑ k ∈ range (n+1), F n k =
      G n (n+2) - G n 0 := by
  -- Extend the shorter row by its zero term so that both sums run over precisely the same
  -- indices.
  have extend : ∑ k ∈ range (n+2), F n k = ∑ k ∈ range (n+1), F n k := by
    rw [sum_range_succ, support, add_zero]
  -- Pair the summands, replace them by successive differences and keep the two endpoints.
  rw [← extend, mul_sum, mul_sum, ← sum_sub_distrib]
  exact (sum_congr rfl fun k hk => cert k (Nat.le_of_lt_succ (mem_range.mp hk))).trans
    (sum_range_sub (G n) (n+2))

/-- Square a binomial coefficient in the integers so that row differences may have either sign. -/
def term (n k : ℕ) : ℤ := (n.choose k : ℤ)^2

/-- Target telescoper after clearing denominators. -/
def residual (n k : ℕ) : ℤ :=
  (n + 1 : ℤ) * term (n+1) k - (4*n + 2 : ℤ) * term n k

/-- Interpolate C(n,k) from rows n = 0,1 of ΔG = residual, with
G(n,0) = 0 and G(n,k+1) = C(n,k) * choose(n,k)^2.
The three relevant binomial coefficients are 1. -/
def guess (n k : ℕ) : ℤ :=
  let a := residual 0 0
  let b := residual 1 0 - a
  let c := residual 1 1
  a + b * n + c * k

/-- The three sampled residuals determine the affine multiplier used in the certificate. -/
theorem guess_eq (n k : ℕ) : guess n k = -1 - 3 * (n : ℤ) + 2 * k := by
  have h : residual 0 0 = -1 ∧ residual 1 0 = -4 ∧ residual 1 1 = 2 := by decide
  rw [guess, h.1, h.2.1, h.2.2]
  ring

/-- Start with zero at the left boundary and multiply the preceding squared coefficient by the
guess thereafter. -/
def flux (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => guess n k * term n k

/-- Adjacent binomial coefficients satisfy a product identity that avoids division at a zero
entry. -/
private theorem adjacent (n k : ℕ) :
    ((k : ℤ) + 1) * (n.choose (k+1) : ℤ) =
      ((n : ℤ) - k) * (n.choose k : ℤ) := by
  -- Count the next-row binomial coefficient with its selected position distinguished.
  have h : ((n : ℤ)+1) * (n.choose k : ℤ) =
      ((n+1).choose (k+1) : ℤ) * ((k : ℤ)+1) := by
    exact_mod_cast Nat.succ_mul_choose_eq n k
  -- Expand by Pascal's rule and move the common term to the other side.
  rw [Nat.choose_succ_succ', Nat.cast_add] at h
  linear_combination -h

/-- No division by a potentially vanishing binomial coefficient. -/
theorem certificate (n k : ℕ) : residual n k = flux n (k+1) - flux n k := by
  -- At zero the incoming flux vanishes and the binomial coefficients are one.
  cases k with
  | zero =>
    simp only [residual, flux, guess_eq, term, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero]
    ring
  | succ k =>
    -- At a successor use Pascal's rule. The remainder factors through the adjacent-entry
    -- identity.
    simp only [residual, flux, guess_eq, term, Nat.choose_succ_succ, Nat.cast_add, Nat.cast_succ]
    linear_combination
      2 * ((n.choose k : ℤ) - (n.choose (k+1) : ℤ)) * adjacent n k

/-- Sum the squared entries of row n, including both endpoints. -/
def row (n : ℕ) : ℤ := ∑ k ∈ range (n+1), term n k

/-- Both boundary fluxes vanish, so the local certificate gives a two-row recurrence for the
sums. -/
theorem row_step (n : ℕ) :
    (n+1 : ℤ) * row (n+1) = (4*n+2 : ℤ) * row n := by
  -- The extra binomial coefficient is zero. It also kills the outgoing flux at the right
  -- endpoint.
  have ht : term n (n+1) = 0 := by simp [term]
  have h := telescope term flux n (n+1) (4*n+2) (fun k _ => certificate n k) ht
  simp only [flux, ht, mul_zero, sub_zero] at h
  exact sub_eq_zero.mp h

/-- Pascal's rule and symmetry give the same recurrence for the middle entry of every even row. -/
private theorem middle_step (n : ℕ) :
    (n+1) * (2*(n+1)).choose (n+1) = (4*n+2) * (2*n).choose n := by
  -- Relate successive rows before using symmetry of the two central entries of the odd row.
  have h : (2*n+1) * (2*n).choose n = (2*n+1).choose (n+1) * (n+1) :=
    Nat.succ_mul_choose_eq (2*n) n
  rw [show 2*(n+1) = (2*n+1)+1 by omega, Nat.choose_succ_succ', ← Nat.choose_symm_half]
  -- Their sum is twice either one, giving the required multiplier.
  calc
    _ = 2 * ((2*n+1).choose (n+1) * (n+1)) := by ring
    _ = _ := by rw [← h]; ring

/-- A second proof of the central binomial identity by the synthesized
certificate. There is no appeal to Vandermonde's convolution. -/
theorem squares (n : ℕ) : ∑ k ∈ range (n+1), n.choose k ^ 2 = (2*n).choose n := by
  -- Work over the integers for the recurrence, then return the nonnegative identity to the
  -- naturals.
  suffices row n = ((2*n).choose n : ℤ) by
    unfold row term at this
    exact_mod_cast this
  -- Both sequences begin at one. At a successor multiply by the same nonzero factor to compare
  -- them.
  induction n with
  | zero => simp [row, term]
  | succ n ih =>
    apply mul_left_cancel₀ (show (n : ℤ) + 1 ≠ 0 by omega)
    rw [row_step, ih]
    exact_mod_cast (middle_step n).symm

end CrossMath.WZ

namespace CrossMath.Rule110

/-- Infinite in both directions. Positive displacement moves a pattern right. -/
abbrev Tape := ℤ → Bool

/-- Shift the tape by reading each bit at its original position before translation. -/
def move (d : ℤ) (x : Tape) : Tape := fun i => x (i-d)

/-- With a zero center copy the right bit. With a one center output zero only if both neighbors
are one. -/
def rule (l c r : Bool) : Bool := if c then (!l || !r) else r

/-- Neighborhoods are ordered 111 through 000. -/
theorem rule_code :
    [rule true true true, rule true true false, rule true false true,
     rule true false false, rule false true true, rule false true false,
     rule false false true, rule false false false] =
    [false, true, true, false, true, true, true, false] := by decide

/-- Apply the three-cell update simultaneously at every integer site. -/
def step (x : Tape) : Tape := fun i => rule (x (i-1)) (x i) (x (i+1))

/-- Evolve the tape for a natural number of steps, beginning with the input at time zero. -/
def run : ℕ → Tape → Tape
  | 0, x => x
  | t+1, x => step (run t x)

/-- A run of t steps followed by s steps is a single run for their sum. -/
theorem run_add (s t : ℕ) (x : Tape) : run (s+t) x = run s (run t x) := by
  -- Peel off the final update of the s-step block to expose the induction hypothesis.
  induction s with
  | zero => rw [Nat.zero_add, run]
  | succ s ih => rw [Nat.succ_add, run, ih, run]

/-- Uniform local updates commute with every integer translation of the tape. -/
theorem run_move (t : ℕ) (d : ℤ) (x : Tape) : run t (move d x) = move d (run t x) := by
  -- Translate after the preceding steps, then compare the three input positions at each site.
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih, run]
    funext i
    simp only [step, move, show i - 1 - d = i - d - 1 by omega,
      show i + 1 - d = i - d + 1 by omega]

/-- The backward light cone is sufficient, even on an infinite tape. -/
theorem local_run (t : ℕ) (x y : Tape) (i : ℤ)
    (h : ∀ j : ℤ, i - t ≤ j → j ≤ i + t → x j = y j) :
    run t x i = run t y i := by
  -- At zero time only the center matters. Each additional tick extends dependence by one cell
  -- per side.
  induction t generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ t ih =>
    simp only [run, step]
    -- The three smaller intervals are all inside the given interval, so each input bit agrees.
    rw [ih (i-1) (fun j _ _ => h j (by omega) (by omega)),
      ih i (fun j _ _ => h j (by omega) (by omega)),
      ih (i+1) (fun j _ _ => h j (by omega) (by omega))]

/-- Repeating a time block that translates a tape adds the same displacement at each repetition. -/
theorem travels {x : Tape} {p : ℕ} {d : ℤ} (h : run p x = move d x) (n : ℕ) :
    run (p*n) x = move (d*n) x := by
  -- At each repetition commute the known displacement through the remaining run.
  induction n with
  | zero => funext i; simp [run, move]
  | succ n ih =>
    rw [Nat.mul_succ, run_add, h, run_move, ih]
    -- Successive shifts add because the second read subtracts another displacement from the
    -- index.
    funext i
    simp only [move, Nat.cast_succ, mul_add, mul_one]
    congr 1
    omega

/-- Repetition of 00010011011111. -/
def ether : Tape := fun i =>
  let k := i % 14
  decide (k = 3 ∨ k = 6 ∨ k = 7 ∨ 9 ≤ k)

/-- Adding fourteen to an index preserves its residue and therefore its background bit. -/
theorem ether_period (i : ℤ) : ether (i+14) = ether i := by
  simp [ether]

/-- One time step shifts this periodic background four cells to the left, checked on fourteen
residues. -/
theorem ether_step : run 1 ether = move (-4) ether := by
  funext i
  change rule (ether (i-1)) (ether i) (ether (i+1)) = ether (i- -4)
  -- Reduce every neighbor and the target index to the same base residue.
  have red (d : ℤ) : ether (i+d) = ether (i%14+d) := by simp only [ether, Int.emod_add_emod]
  rw [sub_eq_add_neg, red (-1), red 1, sub_eq_add_neg, red (- -4),
    show ether i = ether (i%14) by simp [ether]]
  -- The residue lies between zero and thirteen, leaving a finite truth table.
  have h₁ := Int.emod_nonneg i (by decide : (14:ℤ) ≠ 0)
  have h₂ : i % 14 < 14 := Int.emod_lt i (by decide : (14:ℤ) ≠ 0)
  generalize i % 14 = k at h₁ h₂ ⊢
  interval_cases k <;> decide

/-- Repetition of the one-step motion gives a left shift of four cells per tick. -/
theorem ether_travel (t : ℕ) : run t ether = move (-4*t) ether := by
  simpa only [one_mul] using travels ether_step t

/-- Seven steps shift the background by two complete spatial periods and hence restore the tape. -/
theorem ether_cycle : run 7 ether = ether := by
  -- Seven left shifts by four are two whole periods of fourteen.
  rw [ether_travel]
  funext i
  rw [move, show i - -4 * (↑(7 : ℕ) : ℤ) = (i+14)+14 by omega,
      ether_period, ether_period]

/-- The splice has left phase a and right phase b. Outside the light
cone of its seam, it evolves exactly like the corresponding half ether. -/
def splice (a b : ℤ) : Tape := fun i => if i < 0 then ether (i+a) else ether (i+b)

/-- To prove a splice travels, check its finite seam and the background motion with displacement
at most the elapsed time in magnitude. -/
private theorem splice_move (a b d : ℤ) (p : ℕ)
    (speed : ∀ j : ℤ, run p ether j = ether (j-d))
    (hd : -(p:ℤ) ≤ d ∧ d ≤ p)
    (seam : ∀ i : ℤ, -(p:ℤ) ≤ i → i < p → run p (splice a b) i = splice a b (i-d)) :
    run p (splice a b) = move d (splice a b) := by
  funext i
  -- Strictly left of the seam region, the entire interval of dependence has left phase.
  rcases lt_or_ge i (-(p:ℤ)) with hl|hl
  · have h := local_run p (splice a b) (move (-a) ether) i (by
      intro j _ hj
      simp [splice, move, show j < 0 by omega])
    -- The displacement bound keeps the translated target on this same side.
    rw [h, run_move, move, move, speed, splice, if_pos (by omega)]
    congr 1
    omega
  -- Use the supplied check for the middle interval.
  rcases lt_or_ge i (p:ℤ) with hr|hr
  · exact seam i hl hr
  -- On the right the interval of dependence and the translated target both use the right
  -- phase.
  · have h := local_run p (splice a b) (move (-b) ether) i (by
      intro j hj _
      simp [splice, move, show ¬ j < 0 by omega])
    rw [h, run_move, move, move, speed, splice, if_neg (by omega)]
    congr 1
    omega

/-- A right mover and a left mover, with the phases chosen for a collision.
An index offset of +8 shifts the physical pattern by −8 ≡ 6 (mod 14).
The reverse splice has physical offset 8, agreeing with Cook’s widths. -/
def gliderA := splice 0 8
/-- Reverse the two phases to produce the left-moving splice used in the collision. -/
def gliderB := splice 8 0

/-- Over three ticks the right-moving splice advances two sites, verified across its seam. -/
theorem gliderA_step : run 3 gliderA = move 2 gliderA := by
  apply splice_move
  -- A shift left by twelve agrees with a shift right by two modulo the background period.
  · intro j
    rw [ether_travel, move, show j - -4 * (↑(3:ℕ):ℤ) = j-2+14 by omega, ether_period]
  · decide
  -- Only six sites can be influenced by the seam over these three ticks.
  · intro i hl hr
    norm_num at hl hr
    interval_cases i <;> decide

/-- Over four ticks the reverse splice advances two sites to the left. -/
theorem gliderB_step : run 4 gliderB = move (-2) gliderB := by
  apply splice_move
  -- A shift left by sixteen agrees with a shift left by two modulo fourteen.
  · intro j
    rw [ether_travel, move, show j - -4 * (↑(4:ℕ):ℤ) = j- -2+14 by omega, ether_period]
  · decide
  -- The four-tick interval of dependence leaves eight seam sites to check.
  · intro i hl hr
    norm_num at hl hr
    interval_cases i <;> decide

/-- A and B with their seams separated by n+1 background periods. -/
def pair (n : ℕ) : Tape := fun i =>
  if i < 0 then ether i else if i < 14*((n:ℤ)+1) then ether (i+8) else ether i

/-- A whole number of background periods leaves any site unchanged. -/
private theorem shift_periods (i : ℤ) (n : ℕ) : ether (i+14*n) = ether i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, ether_period, ih]

/-- At nonnegative sites the pair agrees with the left mover shifted right by the prescribed
number of periods. -/
private theorem pair_right (n : ℕ) (i : ℤ) (hi : 0 ≤ i) :
    pair n i = (move (14*((n:ℤ)+1)) gliderB) i := by
  let d := 14*((n:ℤ)+1)
  -- The displacement is a whole number of periods, so subtracting it leaves background values
  -- unchanged.
  have per (j : ℤ) : ether (j-d) = ether j := by
    have e := shift_periods (j-d) (n+1)
    rw [show j-d+14*(↑(n+1:ℕ):ℤ) = j by unfold d; omega] at e
    exact e.symm
  -- For nonnegative input only the middle and last regions of the pair remain.
  change pair n i = splice 8 0 (i-d)
  rw [pair, if_neg (not_lt.mpr hi), splice, add_zero, per, show i-d+8=i+8-d by omega, per]
  simp only [sub_lt_zero, d]

/-- Before contact, twelve ticks advance A by eight and B by minus six.
The separation has decreased by exactly one spatial period. -/
theorem pair_step (n : ℕ) : run 12 (pair (n+1)) = move 8 (pair n) := by
  -- Twelve ticks consist of four A periods and three B periods, decreasing the gap by fourteen
  -- cells.
  have ha : run 12 gliderA = move 8 gliderA := by
    simpa using travels gliderA_step 4
  have hb : run 12 gliderB = move (-6) gliderB := by
    simpa using travels gliderB_step 3
  funext i
  -- Left of site twelve the interval of dependence stops before the second seam.
  rcases lt_or_ge i 12 with hi|hi
  · have hg := local_run 12 (pair (n+1)) gliderA i (by
      intro j _ hj
      simp [pair, gliderA, splice, show j < 14*((n:ℤ)+1+1) by omega])
    rw [hg, ha]
    simp [move, gliderA, splice, pair, show i-8 < 14*((n:ℤ)+1) by omega]
  -- From site twelve onward the interval never goes below zero, so the translated B formula
  -- applies.
  · have hg := local_run 12 (pair (n+1)) (move (14*((↑(n+1:ℕ):ℤ)+1)) gliderB) i
      (fun j _ _ => pair_right _ j (by omega))
    -- Its six-cell left motion equals the common right shift after shortening the gap by
    -- fourteen.
    rw [hg, run_move, hb, move, move, move, pair_right _ _ (by omega), move]
    congr 1
    omega

/-- Each row stores fourteen bits at sites 13 down to 0. The finite transition check runs from
site -1 to site 14. Farther away, locality reduces the proof to the background evolution. -/
private def strip : ℕ → ℕ
  | 0 => 0b11001000111110
  | 1 => 0b11101100100011
  | 2 => 0b10111110110010
  | 3 => 0b11100011111011
  | 4 => 0b00110010001110
  | 5 => 0b00111011001011
  | 6 => 0b10101111101111
  | 7 => 0b11111000111000
  | 8 => 0b10001100101100
  | 9 => 0b11001110111110
  | 10 => 0b11101011100011
  | _ => 0b00111110110010

/-- Combine the recorded strip with the freely evolving background on both sides. -/
private def frame (t : ℕ) : Tape := fun i =>
  if 0 ≤ i ∧ i < 14 then (strip t).testBit i.toNat else move (-4*t) ether i

/-- At time zero the recorded strip and its background give exactly the pair at minimum
separation. -/
private theorem frame_start : pair 0 = frame 0 := by
  funext i
  -- Inspect the fourteen recorded bits individually. Outside them the initial background is
  -- unchanged.
  by_cases h : 0 ≤ i ∧ i < 14
  · obtain ⟨h₁,h₂⟩ := h
    interval_cases i <;> decide
  · simp only [pair, frame, if_neg h, move, Nat.cast_zero, mul_zero, sub_zero]
    split
    · rfl
    · rw [if_neg (by omega)]

/-- At time eleven even the recorded strip agrees with the evolving background. -/
private theorem frame_end : frame 11 = run 11 ether := by
  -- Use the known background motion and compare its fourteen values with the last strip.
  rw [ether_travel]
  funext i
  by_cases h : 0 ≤ i ∧ i < 14
  · obtain ⟨h₁,h₂⟩ := h
    interval_cases i <;> decide
  · rw [frame, if_neg h]

set_option maxHeartbeats 1000000 in
/-- Verify one transition of every recorded frame before time eleven, including a one-cell
margin on each side. -/
private theorem frame_step (t : ℕ) (ht : t < 11) : run 1 (frame t) = frame (t+1) := by
  funext i
  -- The one-cell margin covers every neighborhood that can meet the strip in one tick.
  by_cases h : -1 ≤ i ∧ i ≤ 14
  -- Check eleven time transitions at sixteen sites, then select the desired index from this
  -- table.
  · have verify : ∀ s : Fin 11, ∀ n : Fin 16,
        run 1 (frame s.val) (n.val-1 : ℤ) = frame (s.val+1) (n.val-1 : ℤ) := by decide
    have chk := verify ⟨t,ht⟩ ⟨(i+1).toNat,by omega⟩
    simp only [show (↑(i+1).toNat : ℤ) - 1 = i by omega] at chk
    exact chk
  -- Outside the margin all three inputs come from the background, whose next state is already
  -- known.
  · have hu := local_run 1 (frame t) (run t ether) i (by
      intro j hj hk
      rw [frame, if_neg (by omega), ether_travel])
    rw [hu, ← run_add, Nat.add_comm, ether_travel, frame, if_neg (by omega)]

/-- Induction on time validates the recorded tape through time eleven. -/
private theorem frame_correct (t : ℕ) (ht : t ≤ 11) : run t (pair 0) = frame t := by
  -- Start from the recorded pair and advance by the verified transition as long as the bound
  -- permits.
  induction t with
  | zero => exact frame_start
  | succ t ih =>
    rw [show t+1 = 1+t by omega, run_add, ih (by omega), frame_step t (by omega),
      Nat.add_comm]

/-- At minimum separation the pair has reached the background by tick eleven. -/
private theorem final_collision : run 11 (pair 0) = run 11 ether :=
  (frame_correct 11 (by decide)).trans frame_end

/-- After twelve ticks the background has the same phase as after a right shift of eight cells. -/
private theorem ether_step_twelve : run 12 ether = move 8 ether := by
  -- A shift left by forty-eight differs from a shift right by eight by four full periods.
  rw [ether_travel]
  funext i
  rw [move, move, show i - -4 * (↑(12:ℕ):ℤ) = (i-8) + 14*(↑(4:ℕ):ℤ) by omega,
    shift_periods]

/-- An infinite family of genuine glider collisions. The disappearance
time is exact, and there is no finite-window or circular-tape assumption. -/
theorem annihilation (n t : ℕ) :
    run t (pair n) = run t ether ↔ 12*n + 11 ≤ t := by
  -- Once two tapes agree, all later tapes agree because their remaining evolution is
  -- identical.
  have eqAfter (x y : Tape) {s t : ℕ} (h : run s x = run s y) (hst : s ≤ t) :
      run t x = run t y := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    rw [Nat.add_comm, run_add, run_add, h]
  -- Prove equality at the stated time and inequality one tick earlier by induction on the
  -- initial gap.
  have precise (m : ℕ) : run (12*m+11) (pair m) = run (12*m+11) ether ∧
      run (12*m+10) (pair m) ≠ run (12*m+10) ether := by
    induction m with
    | zero =>
      -- For the shortest gap, site seven still differs at tick ten even though tick eleven agrees.
      refine ⟨final_collision, fun h => ?_⟩
      change run 10 (pair 0) = run 10 ether at h
      rw [frame_correct 10 (by decide), ether_travel] at h
      exact (show frame 10 7 ≠ move (-4 * ↑(10:ℕ)) ether 7 by decide) (congrFun h 7)
    | succ m ih =>
      -- Twelve ticks reduce the gap by one period and translate both compared tapes by eight
      -- sites.
      have step_eq (s : ℕ) : run (s+12) (pair (m+1)) = run (s+12) ether ↔
          run s (pair m) = run s ether := by
        rw [run_add, run_add, pair_step, ether_step_twelve, run_move, run_move]
        refine ⟨fun h => ?_, congrArg (move 8)⟩
        -- Reading the translated equality eight cells farther right cancels the common shift.
        funext i
        have hi := congrFun h (i+8)
        simpa [move] using hi
      -- Transfer both consecutive time tests from the shorter gap.
      rw [show 12*(m+1)+11=12*m+11+12 by omega, show 12*(m+1)+10=12*m+10+12 by omega,
          step_eq, Ne, step_eq]
      exact ih
  -- Earlier equality would persist to the last unequal tick. Later equality follows by
  -- persistence.
  exact ⟨fun h => by
    by_contra hlt
    exact (precise n).2 (eqAfter _ _ h (by omega)),
    fun h => eqAfter _ _ (precise n).1 h⟩

end CrossMath.Rule110

namespace CrossMath.Tag

/-- The cyclic system stores a finite binary word. -/
abbrev Bits := List Bool
/-- Each entry is a finite word that the corresponding step may append to the tape. -/
abbrev Program := List Bits

/-- A single appendant consumes one bit. An empty tape stays empty. -/
def tick (w a : Bits) : Bits :=
  match w with
  | [] => []
  | b :: tail => if b then tail ++ a else tail

/-- A full pass starts and ends at phase zero of the appendant list. -/
def cycle (p : Program) (w : Bits) : Bits := p.foldl tick w

variable {α : Type*} [DecidableEq α]

/-- Record a true bit at every matching key. With distinct exhaustive keys there is exactly one. -/
def bits (keys : List α) (a : α) : Bits := keys.map (fun k => decide (a = k))

/-- Replace each source symbol by its fixed-size block and concatenate in order. -/
def encode (keys w : List α) : Bits := w.flatMap (bits keys)

/-- List the encoded productions followed by as many empty appendants. The deletion-two
interpretation in `two_tag_cycle` uses distinct exhaustive keys and a tape with two symbols
or more. -/
def compile (keys : List α) (P : α → List α) : Program :=
  keys.map (fun x => encode keys (P x)) ++ keys.map (fun _ => [])

/-- Each key contributes one production and one empty entry to the cyclic program. -/
theorem program_length (keys : List α) (P : α → List α) :
    (compile keys P).length = 2*keys.length := by simp [compile, two_mul]

/-- Each symbol triggers only its own appendant. -/
theorem lookup (keys : List α) (h : keys.Nodup) (f : α → Bits) (a : α) (w : Bits) :
    cycle (keys.map f) (bits keys a ++ w) = w ++ if a ∈ keys then f a else [] := by
  -- Read the first key and then use the induction hypothesis on the remaining keys.
  induction keys generalizing w with
  | nil => simp [cycle, bits]
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := List.nodup_cons.mp h
    have step : cycle ((k::ks).map f) (bits (k::ks) a ++ w) =
        cycle (ks.map f) (tick (decide (a=k) :: (bits ks a ++ w)) (f k)) := rfl
    rw [step]
    -- A match appends its word. Distinctness excludes any later match.
    by_cases e : a = k
    · subst k
      simp only [tick, decide_true, ↓reduceIte, List.append_assoc]
      rw [ih hks]
      simp [hk]
    -- A mismatch discards the zero bit and passes the lookup to the remaining keys.
    · simp only [tick, e, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih hks]
      simp [e]

/-- A deletion-two tag step is exactly one pass through the cyclic program.
No behavior is assumed for an input with fewer than two symbols. -/
theorem two_tag_cycle (keys : List α) (h : keys.Nodup) (all : ∀ a : α, a ∈ keys)
    (P : α → List α) (x y : α) (w : List α) :
    cycle (compile keys P) (encode keys (x :: y :: w)) =
      encode keys (w ++ P x) := by
  -- Separate the two halves of the cyclic program and the first two encoded blocks.
  have split : ∀ p q s, cycle (p ++ q) s = cycle q (cycle p s) :=
    fun _ _ _ => List.foldl_append
  have enc (a : α) (r : List α) : encode keys (a :: r) = bits keys a ++ encode keys r := rfl
  -- The first lookup appends the selected production and the second consumes its block without
  -- output.
  rw [compile, split, enc, lookup _ h, if_pos (all x), enc, List.append_assoc,
    lookup _ h, if_pos (all y), List.append_nil]
  simp only [encode, List.flatMap_append]

/-- A legal trace stops before any attempt to delete past the end. -/
inductive Trace (P : α → List α) : ℕ → List α → List α → Prop
  | zero (w) : Trace P 0 w w
  | next {x y w z t} : Trace P t (w ++ P x) z → Trace P (t+1) (x::y::w) z

/-- With distinct exhaustive keys, iterating one cycle per legal deletion step reproduces the
encoded terminal word. -/
theorem simulate {P : α → List α} {t : ℕ} {u v : List α} (ht : Trace P t u v)
    (keys : List α) (h : keys.Nodup) (all : ∀ a : α, a ∈ keys) :
    (cycle (compile keys P))^[t] (encode keys u) = encode keys v := by
  -- Zero steps take no cycles. Each next step supplies both symbols for the one-cycle rule.
  induction ht with
  | zero => rfl
  | next _ ih => rw [Function.iterate_succ_apply, two_tag_cycle _ h all, ih]

/-- Equal encoded words really represent the same source word. The proof
uses the fixed block length and reads the bit at the first source symbol. -/
theorem encode_injective (keys : List α) (all : ∀ a : α, a ∈ keys) :
    Function.Injective (encode keys) := by
  -- A symbol guarantees at least one key by exhaustiveness, so no nonempty word encodes to the
  -- empty word.
  have nonempty (x : α) (w : List α) : encode keys (x :: w) ≠ [] := by
    have hk : keys ≠ [] := by
      intro hk
      have hx := all x
      rw [hk] at hx
      exact List.not_mem_nil hx
    simp [encode, bits, hk]
  -- Each block has the same length. Compare the two source words by induction.
  have blen (x : α) : (bits keys x).length = keys.length := by simp [bits]
  intro u v
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact fun _ => rfl
    | cons y w => exact fun e => False.elim (nonempty y w e.symm)
  | cons x u ih =>
    cases v with
    | nil => exact fun e => False.elim (nonempty x u e)
    | cons y v =>
      intro e
      change bits keys x ++ encode keys u = bits keys y ++ encode keys v at e
      -- Take and drop one block to separate equality of heads from equality of the remaining
      -- encodings.
      have hd := congrArg (List.take keys.length) e
      have tl := congrArg (List.drop keys.length) e
      rw [List.take_left' (blen x), List.take_left' (blen y)] at hd
      rw [List.drop_left' (blen x), List.drop_left' (blen y)] at tl
      -- At the key for the second head its bit is true, forcing the first symbol to agree with it.
      unfold bits at hd
      have hxy := List.map_inj_left.mp hd y (all y)
      have xy : x = y := by simpa using hxy
      rw [xy, ih tl]

open CrossMath.Rule110

/-- A proposed embedding only has to implement one schedule pass at a time.
The observation can ignore intermediate transient states. The elapsed time
may depend on the machine configuration. -/
def Implements (p : Program) (observe : Tape → Option Bits) : Prop :=
  ∀ (x : Tape) (w : Bits), observe x = some w →
    ∃ d : ℕ, 0 < d ∧ observe (run d x) = some (cycle p w)

/-- With an observed start and one-pass implementation, t cycles are observable after at least t
ticks. -/
theorem run_cycles {p : Program} {observe : Tape → Option Bits} (h : Implements p observe)
    (t : ℕ) {x : Tape} {w : Bits} (start : observe x = some w) :
    ∃ d : ℕ, t ≤ d ∧ observe (run d x) = some ((cycle p)^[t] w) := by
  -- The initial observation costs no ticks. Each subsequent pass takes a positive number of
  -- ticks.
  induction t with
  | zero => exact ⟨0, Nat.le_refl 0, start⟩
  | succ t ih =>
    obtain ⟨d, hd, seen⟩ := ih
    obtain ⟨k, hk, next⟩ := h _ _ seen
    -- Add elapsed times and combine the two runs to identify the next observed word.
    refine ⟨k+d, by omega, ?_⟩
    rw [run_add, Function.iterate_succ_apply']
    exact next

/-- Conditional reduction to a single cyclic-tag pass. Every legal
deletion-two trace then has a Rule 110 observation with its exact output.
This theorem does not construct the observation or a computable initialization.
In particular, it does not assert that an arbitrary observer is effective. -/
theorem transfer {P : α → List α} {t : ℕ} {u v : List α} (ht : Trace P t u v)
    (keys : List α) (h : keys.Nodup) (all : ∀ a : α, a ∈ keys)
    {observe : Tape → Option Bits} (passes : Implements (compile keys P) observe)
    {x : Tape} (start : observe x = some (encode keys u)) :
    ∃ d : ℕ, t ≤ d ∧ ∀ z, observe (run d x) = some (encode keys z) ↔ v = z := by
  -- Iterate the assumed observation law and identify the coded result using the legal trace.
  obtain ⟨d,hd,seen⟩ := run_cycles passes t start
  rw [simulate ht keys h all] at seen
  refine ⟨d,hd, fun z => ?_⟩
  -- Injectivity of the encoding turns equality of observed bits into equality of the source
  -- words.
  rw [seen, Option.some.injEq]
  exact (encode_injective keys all).eq_iff

end CrossMath.Tag
