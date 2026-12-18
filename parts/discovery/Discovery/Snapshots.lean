import Discovery.Pairs
import Mathlib.Tactic.LinearCombination

/-! Derivative-free two-site protocol. The first actuator advances sites
1 and 2, the second advances sites 2 and 3. Read Q immediately.

What is proved, in plain words. In the four-oscillator ring of `Discovery.Ring` the hidden state
is A (quarter turn), B (alternating) or C (adjacent pairs). Each trial starts from a fresh copy
of the hidden state, advances two adjacent sites by an angle u (position false: sites 1 and 2;
position true: sites 2 and 3) and immediately reads the squared coherence Q itself, with no
derivative. The reading is the number
`snapshot u state position`, and `amplitude u = (1 - cos u)/4`.
* `snapshot_eq`: the noiseless reading is the table `code` of `Discovery.Ring` with the coupling
  K replaced by 2 amplitude(u). So A reads amplitude at both positions, B reads 0 at both, C
  reads 2 amplitude at false and 0 at true.
* `slope_redundant`: at u = pi/2 the noiseless slope readout of `Discovery.Ring` is 2 K times
  the noiseless snapshot. The identity compares the two noiseless tables only.
* `Overlap`, `overlap_iff`: two candidate records x, z (readings at the positions of a schedule s)
  overlap with additive error eta when some record y is within eta of x outside a shared erased
  set E (at most e positions) and a private set B (at most t), and within eta of z outside E
  and a private set C (at most t). This happens exactly when some set d of at most e + 2 t
  positions has |x i - z i| <= 2 eta at every position outside d (for eta >= 0).
* `SnapshotWorks`, `snapshot_iff`: assume g > 0 and eta >= 0. Each explanation has one gain
  for the whole schedule, at least g, and the two gains may differ. Under these hypotheses no
  two distinct states overlap if and only if 2 eta < g amplitude(u) and each of the two
  positions is used on more than e + 2 t trials.
* `optimal_snapshots`: under the same hypotheses, some angle works if and only if eta < g/4 and
  the same counts hold; the half-turn u = pi (amplitude 1/2) is the best angle.

Idea of the argument. `overlap_iff` is the triangle inequality in one direction and a midpoint
record in the other. When the amplitude is positive, A is nonzero at both positions, B is zero
at both, and C is nonzero only at false. Two predictions can share a reading on any trial where
they differ by at most 2 eta. If all false trials can be omitted, B and C agree on the surviving
trials (both read 0 at true). If all true trials can be omitted, A and C agree on the surviving
trials, with gains 2 g and g. If instead no position can be fully deleted and 2 eta < g
amplitude, each pair of distinct states keeps a position where one reading is 0 and the other
is at least g amplitude, which exceeds 2 eta.

Comparison with the literature. The count e + 2 t is the usual budget for errors and erasures in
coding theory: a code of minimum distance d corrects s errors and t erasures when 2 s + t < d,
and the solution of Problem 1.1.3 in [Blaum2019] (Section 1.1) argues that two codewords both
consistent with a received word can differ only on the erased positions and the two sets of
error positions. The forward half of `overlap_iff` is that counting argument with real-valued
readings and a tolerance, giving the factor 2 eta from the triangle inequality. The source
states only sufficiency. The converse of `overlap_iff` for two fixed real records constructs a
midpoint record on the retained trials; the unknown gains enter only in `SnapshotWorks` and
`snapshot_iff`. We did not find this equivalence, or the separation theorem, stated in the
sources consulted, and no published proof of them was read.

References
[Blaum2019] M. Blaum, "A Short Course on Error-Correcting Codes", arXiv:1908.09903 (2019).
  Section 1.1, Problem 1.1.3 with its solution. -/
noncomputable section
open Real Finset
namespace Discovery.Ring
open State

/-- The noiseless reading of Q right after advancing two adjacent sites by the angle u, in
state A, B or C, at position false (sites 1, 2) or true (sites 2, 3). Each entry is Q evaluated at
the four phases of the state after the advance; the next theorem gives the closed form. -/
def snapshot (u : ℝ) : State → Bool → ℝ
  | A, false => Q u (π/2+u) π (π+π/2)
  | A, true  => Q 0 (π/2+u) (π+u) (π+π/2)
  | B, false => Q u (π+u) 0 π
  | B, true  => Q 0 (π+u) u π
  | C, false => Q u u π π
  | C, true  => Q 0 u (π+u) π

/-- The amplitude (1 - cos u)/4: the reading of state A at either position after a pulse of
angle u. It is 0 for u = 0, 1/4 for a quarter turn and 1/2 for a half turn, its largest
value. -/
def amplitude (u : ℝ) := (1-cos u)/4

/-- The snapshot table equals `code` with K = 2 amplitude(u): state A gives amplitude at both
positions, B reads 0, C reads 2 amplitude at false and 0 at true. Why: represent each phase
theta by the unit complex number exp(i theta). In each of A, B, C the four phasors sum to 0, so
after rotating the two selected sites by u the total is (exp(i u) - 1) s, where s is the sum of
the two selected phasors. The squared modulus |s|^2 is 2 at both positions for A, 0 at both for
B, and 4 at false and 0 at true for C. Since |exp(i u) - 1|^2 = 2 (1 - cos u) and Q divides the
squared modulus by 16, these are the table entries. The Lean proof expands Q with the addition
formulas and the exact values of sine and cosine at multiples of pi/2; where sin^2 u + cos^2 u
= 1 is needed it is supplied to `linear_combination` (coefficient 1/8 or 1/4), and the other
cases are polynomial identities (`ring`). -/
theorem snapshot_eq (u : ℝ) (i : State) (w : Bool) :
    snapshot u i w = code (2*amplitude u) i w := by
  cases i <;> cases w <;>
    simp only [snapshot,code,Q,X,Y,amplitude,sin_add,cos_add,sin_zero,cos_zero,
      sin_pi,cos_pi,sin_pi_div_two,cos_pi_div_two]
  · linear_combination (1:ℝ)/8 * sin_sq_add_cos_sq u
  · linear_combination (1:ℝ)/8 * sin_sq_add_cos_sq u
  · ring
  · ring
  · linear_combination (1:ℝ)/4 * sin_sq_add_cos_sq u
  · ring

/-- The noiseless slope readout equals 2 K times the noiseless snapshot at the quarter turn
pi/2, where the amplitude is 1/4. Proof: `readout_eq` gives `code K`, and `snapshot_eq` gives
`code (1/2)` because the amplitude is 1/4. Every table entry is linear in its parameter, so
multiplying the latter table by 2 K gives the former. The statement compares
noiseless tables only; the two protocols have different error models. -/
theorem slope_redundant (K : ℝ) (i : State) (w : Bool) :
    readout K i w = 2*K*snapshot (π/2) i w := by
  rw [readout_eq,snapshot_eq]
  cases i <;> cases w <;> simp only [code,amplitude,cos_pi_div_two] <;> ring

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {w : ι → Bool} {u g η : ℝ} {e t : ℕ}

/-- Raw additive error. Both explanations ignore the same set E of erased trials; each may
also ignore its own set of trials with arbitrary readings. In symbols: there are sets
E, B, C of positions with sizes at most e, t, t, and a record y within eta of x on every position
of s outside E and B and within eta of z on every position of s outside E and C. -/
def Overlap (s : Finset ι) (x z : ι → ℝ) (η : ℝ) (e t : ℕ) : Prop :=
  ∃ E B C : Finset ι, E.card ≤ e ∧ B.card ≤ t ∧ C.card ≤ t ∧
    ∃ y : ι → ℝ,
      (∀ i ∈ s, i ∉ E → i ∉ B → |y i-x i| ≤ η) ∧
      (∀ i ∈ s, i ∉ E → i ∉ C → |y i-z i| ≤ η)

/-- Two records overlap with additive error eta (eta >= 0) exactly when they agree to within
2 eta outside some set of at most e + 2 t positions. Forward: take that set to be E, B and C
together (size at most e + t + t); at any other position y is within eta of both x and z, so
|x - z| <= 2 eta by the triangle inequality. Backward: use `split_budget` to cover the set by
sets E, B, C of sizes at most e, t, t, and let y be z on B (where x need not be matched), x on C outside B
(where z need not be matched), and the midpoint (x + z)/2 elsewhere. A position in both B and C
needs no match for either record. Outside E, B and C the position is outside the set, so
|x - z| <= 2 eta and the midpoint is at distance |x - z|/2 <= eta from each of x and z. -/
theorem overlap_iff {x z : ι → ℝ} (hη : 0 ≤ η) :
    Overlap s x z η e t ↔ ∃ d : Finset ι, d.card ≤ e+2*t ∧
      ∀ i ∈ s \ d, |x i-z i| ≤ 2*η := by
  constructor
  -- Forward: d = E, B, C together; its size is at most e + t + t by the union bound.
  · rintro ⟨E,B,C,hE,hB,hC,y,p,q⟩
    refine ⟨E ∪ (B ∪ C),?_,?_⟩
    · have := card_union_le B C
      have := card_union_le E (B ∪ C)
      omega
    -- Outside d, y is within eta of x and of z, so |x - z| <= |x - y| + |y - z| <= 2 eta.
    · intro i hi
      simp only [mem_sdiff,mem_union,not_or] at hi
      have a := abs_le.mp (p i hi.1 hi.2.1 hi.2.2.1)
      have b := abs_le.mp (q i hi.1 hi.2.1 hi.2.2.2)
      rw [abs_le]; constructor <;> linarith
  · rintro ⟨d,hd,h⟩
    obtain ⟨E,B,C,hE,hB,hC,cover⟩ := split_budget hd
    refine ⟨E,B,C,hE,hB,hC,fun i =>
      if i ∈ B then z i else if i ∈ C then x i else (x i+z i)/2,?_,?_⟩
    -- y against x, at a position outside E and B: on C, y = x exactly; elsewhere the position is
    -- outside d (it is in none of E, B, C), so |x - z| <= 2 eta and the midpoint is within eta.
    · intro i hi a b
      simp only [if_neg b]
      by_cases c : i ∈ C
      · rwa [if_pos c,sub_self,abs_zero]
      have r := abs_le.mp (h i (mem_sdiff.mpr ⟨hi,fun k =>
        ((cover i k).resolve_left a).elim b c⟩))
      rw [if_neg c,abs_le]; constructor <;> linarith
    -- y against z, outside E and C: on B, y = z exactly; elsewhere the same midpoint argument.
    · intro i hi a c
      simp only [if_neg c]
      by_cases b : i ∈ B
      · rwa [if_pos b,sub_self,abs_zero]
      have r := abs_le.mp (h i (mem_sdiff.mpr ⟨hi,fun k =>
        ((cover i k).resolve_left a).elim b c⟩))
      rw [if_neg b,abs_le]; constructor <;> linarith

/-- Gain is constant over the experiment, unknown and bounded below by g.
The two competing candidate explanations may fit different gains (assume g > 0 and eta >= 0
in the theorems below). In symbols: for every
two distinct states a, b and all gains p, q >= g, the records p * snapshot a and q * snapshot b
at the positions w i of the schedule s do not overlap with additive error eta, e erased and t
replaced positions. -/
def SnapshotWorks (s : Finset ι) (w : ι → Bool) (u g η : ℝ) (e t : ℕ) : Prop :=
  ∀ a b : State, a ≠ b → ∀ p q : ℝ, g ≤ p → g ≤ q →
    ¬ Overlap s (fun i => p * snapshot u a (w i)) (fun i => q * snapshot u b (w i)) η e t

/-- On the two-location menu one snapshot at each position suffices in
the absence of faults when the amplitude is positive. The noise threshold and both counts are
sharp. Statement (g > 0, eta >= 0): no two distinct states can overlap if and only if
2 eta < g amplitude(u) and each position v is used on strictly more than e + 2 t trials of the
schedule. Without faults (e = t = 0, eta = 0) the conditions say that the amplitude is positive
and both positions are read at least once. -/
theorem snapshot_iff (hg : 0 < g) (hη : 0 ≤ η) :
    SnapshotWorks s w u g η e t ↔
      2*η < g*amplitude u ∧ ∀ v : Bool, e+2*t < (s.filter fun i => w i = v).card := by
  -- amplitude >= 0 since cos <= 1; and the noiseless readings of the three states, read off
  -- from `snapshot_eq`: A reads amplitude, B reads 0, C reads 2 amplitude at false, 0 at true.
  have amp : 0 ≤ amplitude u := div_nonneg (sub_nonneg.mpr (cos_le_one u)) (by norm_num)
  have a (v : Bool) : snapshot u A v = amplitude u := by
    rw [snapshot_eq]; cases v <;> simp [code]
  have b (v : Bool) : snapshot u B v = 0 := by
    rw [snapshot_eq]; cases v <;> simp [code]
  have c : snapshot u C false = 2 * amplitude u := by rw [snapshot_eq]; rfl
  have c' : snapshot u C true = 0 := by rw [snapshot_eq]; rfl
  constructor
  -- Forward: if either condition fails, exhibit two states that overlap.
  · intro H
    constructor
    -- Noise too large (g amplitude <= 2 eta): A and B, both with gain g, differ by g amplitude at
    -- every position, which is at most 2 eta, so with nothing deleted they overlap.
    · by_contra! bad
      apply H A B (by decide) g g le_rfl le_rfl
      rw [overlap_iff hη]
      refine ⟨∅,by simp,fun i _ => ?_⟩
      simpa only [a,b,mul_zero,sub_zero,abs_of_nonneg (mul_nonneg hg.le amp)] using bad
    -- Position v is used on at most e + 2 t trials, so the deleted set d can contain all of them.
    · intro v
      by_contra! small
      cases v
      -- v = false: B and C both read 0 at the remaining position true, so they overlap.
      · apply H B C (by decide) g g le_rfl le_rfl
        rw [overlap_iff hη]
        refine ⟨_,small,fun i hi => ?_⟩
        obtain ⟨si,ni⟩ := mem_sdiff.mp hi
        have wi : w i = true := Bool.eq_true_of_not_eq_false
          (fun h => ni (mem_filter.mpr ⟨si,h⟩))
        simp only [wi,b,c',mul_zero,sub_zero,abs_zero]; linarith
      -- v = true: with gain 2 g on A and g on C the two states read the same at false (2 g
      -- amplitude each), the only position left, so they overlap.
      · apply H A C (by decide) (2*g) g (by linarith) le_rfl
        rw [overlap_iff hη]
        refine ⟨_,small,fun i hi => ?_⟩
        obtain ⟨si,ni⟩ := mem_sdiff.mp hi
        have wi : w i = false := Bool.eq_false_of_not_eq_true
          (fun h => ni (mem_filter.mpr ⟨si,h⟩))
        simp only [wi,a,c,abs_le]; constructor <;> linarith
  -- Backward: suppose states i != j with gains p, q >= g overlap, and get the deleted set d.
  · rintro ⟨gap,counts⟩ i j ne p q hp hq H
    obtain ⟨d,hd,h⟩ := (overlap_iff hη).mp H
    -- Since d has fewer elements than the trials at position v, some trial k at position v lies
    -- outside d, so the two readings at v differ by at most 2 eta.
    have rem (v : Bool) :
        |p * snapshot u i v - q * snapshot u j v| ≤ 2*η := by
      obtain ⟨k,hk⟩ := sdiff_nonempty_of_card_lt_card (hd.trans_lt (counts v))
      obtain ⟨sk,nk⟩ := mem_sdiff.mp hk
      obtain ⟨k',wk⟩ := mem_filter.mp sk
      rw [← wk]
      exact h k (mem_sdiff.mpr ⟨k',nk⟩)
    have f := abs_le.mp (rem false)
    have t' := abs_le.mp (rem true)
    -- The gains are at least g, so p amplitude and q amplitude are at least g amplitude.
    have pp := mul_le_mul_of_nonneg_right hp amp
    have qq := mul_le_mul_of_nonneg_right hq amp
    -- Each distinct pair has a position where one reading is 0 and the other is at least
    -- g amplitude (A against B at either position, A against C at true, B against C at false), which
    -- exceeds 2 eta: a contradiction with f and t'. Equal states are excluded by ne.
    cases i <;> cases j <;> first | exact ne rfl | (simp only [a,b,c,c'] at f t'; linarith)

/-- Half-turns give the best possible amplitude. The error equality
case always permits an ambiguous pair. Statement (g > 0, eta >= 0): some angle u makes the
snapshot protocol work exactly when eta < g/4 and each position is used on more than e + 2 t
trials. The amplitude is at most 1/2, so `snapshot_iff` forces 2 eta < g/2; conversely u = pi has
amplitude 1/2. At eta = g/4 the strict inequality fails for every angle. -/
theorem optimal_snapshots (hg : 0 < g) (hη : 0 ≤ η) :
    (∃ u, SnapshotWorks s w u g η e t) ↔
      η < g/4 ∧ ∀ v : Bool, e+2*t < (s.filter fun i => w i = v).card := by
  constructor
  -- Forward: `snapshot_iff` gives 2 eta < g amplitude, and amplitude <= 1/2 because cos >= -1.
  · rintro ⟨u,H⟩
    obtain ⟨a,b⟩ := (snapshot_iff hg hη).mp H
    have up : amplitude u ≤ 1/2 := by unfold amplitude; linarith [neg_one_le_cos u]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left up hg.le],b⟩
  -- Backward: take the half turn u = pi, where cos pi = -1 and the amplitude is 1/2, so the
  -- noise condition 2 eta < g/2 is eta < g/4.
  · rintro ⟨a,b⟩
    refine ⟨π,(snapshot_iff hg hη).mpr ⟨?_,b⟩⟩
    rw [amplitude,cos_pi]; linarith
end Discovery.Ring
