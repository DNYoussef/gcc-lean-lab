import Synergetics.WaveReflectionSides
import Synergetics.ParentGroup

/-!
# Chains of strict Coxeter comparisons

A generating step reverses an aligned sign or coordinate ordering.
We can also change signed frames, swap endpoints and compose comparisons.
A chain strictly increases quadrance. Between pairs of distinct sites, the
ordinary deletion totals differ by round 4m, regardless of chain length.

At any later threshold, this leaves just two questions. Can histories
coincide for different unordered pairs of endpoint keys? For matching
endpoint keys, can intact cross-walk histories coincide on incomparable,
inequivalent pairs?

In a generating step we reflect one endpoint. That step
increases squared separation and
strictly decreases the signal. `Chain.compare` keeps the
same evaluation time at every step, four times the scale.

Reflection-generated orders occur in [BarreraRodriguezOmar2009],
Definition 1.1. The probability comparison in [White2016],
Theorem 1, uses weak Bruhat order on a Coxeter group. Here
the objects are pairs of sites, with independent choices of
frame for the two pairs. No identification with either group
order is assumed.

For the transfer to deletion totals compare the group
removal formula in [SunEtAl2021], Lemma 3. When the scale is
positive and the length bound is at least four times the scale,
`detects_iff_residual` isolates two conditions still needed
for general recovery.

References
[White2016] Graham White.
The weak Bruhat order for random walks on Coxeter groups.
Preprint, version 1, 2016. arxiv:1611.04098

[BarreraRodriguezOmar2009] Carlos Barrera-Rodriguez and Mohamed Omar.
Lecture 7, Bruhat Order.
University of California, Davis, MAT 280, 2009.

[SunEtAl2021] Yang Sun, Wei Zhao and Junjie Zhou.
Structural Interventions in Networks.
Preprint, version 2, 2021. arxiv:2101.12420
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Wave
open FCC Coxeter
open Coxeter.Frame (quadrance)

variable {m n : ℕ} {a b c d e f : FCC.Point}

/-- The two unordered pairs have matching single-site orbit labels. -/
def Matched (a b c d : FCC.Point) : Prop :=
  (key a = key c ∧ key b = key d) ∨ (key a = key d ∧ key b = key c)

/-- Matching endpoint keys up to interchange is transitive. -/
theorem Matched.trans (u : Matched a b c d) (v : Matched c d e f) : Matched a b e f := by
  unfold Matched at *
  rcases u with ⟨u,w⟩ | ⟨u,w⟩ <;> rcases v with ⟨v,r⟩ | ⟨v,r⟩ <;> simp only [u,w,v,r] <;> tauto

/-- Strict comparisons closed under independent changes of signed frame,
independent endpoint swaps, and composition. -/
inductive Chain (m : ℕ) : FCC.Point → FCC.Point → FCC.Point → FCC.Point → Prop where
  | axis {a b} (ha : Inside m a) (hb : Inside m b) (pa : 0 < a.1) (pb : 0 < b.1) :
      Chain m a b a (flipX b)
  | diagonal {a b} (ha : Inside m a) (hb : Inside m b)
      (pa : a.2.1 < a.1) (pb : b.2.1 < b.1) :
      Chain m a b a (swapXY b)
  | reframe {a b c d} (s t : Signed) (h : Chain m a b c d) :
      Chain m (operate s a) (operate s b) (operate t c) (operate t d)
  | left {a b c d} (h : Chain m a b c d) : Chain m b a c d
  | right {a b c d} (h : Chain m a b c d) : Chain m a b d c
  | trans {a b c d e f} (u : Chain m a b c d) (v : Chain m c d e f) :
      Chain m a b e f

/-- Applying the same signed permutation to the two sites preserves the weighted count. -/
theorem signal_operate (s : Signed) (ha : Inside m a) (hb : Inside m b) (n : ℕ) :
    signal m n (operate s a) (operate s b) = signal m n a b := by
  apply Eq.symm
  exact signal_invariant ⟨operate s,operate s⁻¹,signed_action m s,
    by simpa only [inv_inv] using signed_action m s⁻¹,.inl ⟨rfl,rfl⟩⟩ ha hb n

/-- Interchanging the two sites preserves the weighted signal. -/
theorem signal_comm (ha : Inside m a) (hb : Inside m b) (n : ℕ) :
    signal m n a b = signal m n b a := by
  apply signal_eq
  intro i _
  exact (crystal m).hit_symm ((mem_crystal ..).mpr ha) ((mem_crystal ..).mpr hb) i

/-- Squared separation is symmetric in its endpoints. -/
private theorem quad_comm (a b : FCC.Point) : quadrance a b = quadrance b a := by
  unfold quadrance
  ring

/-- Record site membership, matched endpoint keys, increasing squared separation and decreasing signal.
-/
structure Comparison (m : ℕ) (a b c d : FCC.Point) : Prop where
  ha : Inside m a
  hb : Inside m b
  hc : Inside m c
  hd : Inside m d
  matched : Matched a b c d
  farther : quadrance a b < quadrance c d
  signal_lt : signal m (4*m) c d < signal m (4*m) a b

/-- Reflection order is simultaneously a strict quadrance order and a
reverse strict order for the walk statistic. -/
theorem Chain.compare (h : Chain m a b c d) : Comparison m a b c d := by
  induction h with
  | @axis a b ha hb pa pb =>
    refine ⟨ha,hb,ha,((mirror_flipX m).action _ hb).1,.inl ⟨rfl,?_⟩,?_,
      signal_flipX_lt ha hb pa pb⟩
    · simp only [key,peak,low,mass,flipX,Int.natAbs_neg]
    -- Negating the first coordinate of the target increases squared separation by four times the
    -- product of the first coordinates.
    · simp only [quadrance,flipX]
      nlinarith [mul_pos pa pb]
  | @diagonal a b ha hb pa pb =>
    refine ⟨ha,hb,ha,((mirror_swapXY m).action _ hb).1,.inl ⟨rfl,?_⟩,?_,
      signal_swapXY_lt ha hb pa pb⟩
    · simp only [key,peak,low,mass,swapXY,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,
        max_comm,max_assoc,max_left_comm,min_comm,min_assoc,min_left_comm]
    · simp only [quadrance,swapXY]
      -- For the swap the increase is twice the product of the two positive coordinate gaps.
      nlinarith [mul_pos (sub_pos.mpr pa) (sub_pos.mpr pb)]
  | reframe s t _ ih =>
    refine ⟨(inside_operate ..).mpr ih.ha,(inside_operate ..).mpr ih.hb,
      (inside_operate ..).mpr ih.hc,(inside_operate ..).mpr ih.hd,?_,?_,?_⟩
    · simp only [Matched,key_operate]
      exact ih.matched
    · simp only [Frame.quadrance_operate]
      exact ih.farther
    -- Reframing acts independently on the two counts, preserving each separately.
    · rw [signal_operate t ih.hc ih.hd,signal_operate s ih.ha ih.hb]
      exact ih.signal_lt
  | left _ ih =>
    refine ⟨ih.hb,ih.ha,ih.hc,ih.hd,?_,?_,?_⟩
    · have k := ih.matched
      unfold Matched at *
      tauto
    · rw [quad_comm]
      exact ih.farther
    · rw [signal_comm ih.hb ih.ha]
      exact ih.signal_lt
  | @right a b c d _ ih =>
    refine ⟨ih.ha,ih.hb,ih.hd,ih.hc,?_,?_,?_⟩
    · have k := ih.matched
      unfold Matched at *
      tauto
    · rw [quad_comm d c]
      exact ih.farther
    · rw [signal_comm ih.hd ih.hc]
      exact ih.signal_lt
  | trans _ _ u v =>
    -- Compose both strict inequalities at the same time, in opposite directions.
    exact ⟨u.ha,u.hb,v.hc,v.hd,u.matched.trans v.matched,
      u.farther.trans v.farther,v.signal_lt.trans u.signal_lt⟩



/-- Arbitrary conjugate of a coordinate reflection. -/
theorem Chain.flipIn (s : Signed) (ha : Inside m a) (hb : Inside m b)
    (pa : 0 < (operate s a).1) (pb : 0 < (operate s b).1) :
    Chain m a b a (operate s⁻¹ (flipX (operate s b))) := by
  have h := Chain.axis ((inside_operate ..).mpr ha) ((inside_operate ..).mpr hb) pa pb
  simpa only [operate_inv] using h.reframe s⁻¹ s⁻¹

/-- Arbitrary conjugate of a coordinate interchange, including reflection
in a plane where two signed coordinates are opposite. -/
theorem Chain.swapIn (s : Signed) (ha : Inside m a) (hb : Inside m b)
    (pa : (operate s a).2.1 < (operate s a).1) (pb : (operate s b).2.1 < (operate s b).1) :
    Chain m a b a (operate s⁻¹ (swapXY (operate s b))) := by
  have h := Chain.diagonal ((inside_operate ..).mpr ha) ((inside_operate ..).mpr hb) pa pb
  simpa only [operate_inv] using h.reframe s⁻¹ s⁻¹

/-- Given matching keys and distinct endpoints in each pair, equal deletion histories are equivalent to
equal connecting counts through the same length. -/
theorem Matched.history_iff_hit (km : Matched a b c d) (ha : Inside m a) (hb : Inside m b)
    (hc : Inside m c) (hd : Inside m d) (hab : a ≠ b) (hcd : c ≠ d) (n : ℕ) :
    (∀ i ≤ n, deletedPair m a b i = deletedPair m c d i) ↔
    (∀ i ≤ n, (crystal m).hit b i a = (crystal m).hit d i c) := by
  -- Reverse one pair when the matching of the two keys is crossed.
  rcases km with ⟨u,v⟩ | ⟨u,v⟩
  · exact pair_history_iff_hit ha hb hc hd hab hcd u v n
  · have eq (i : ℕ) : deletedPair m c d i = deletedPair m d c i := (crystal m).pair_symm c d i
    simp only [eq,(crystal m).hit_symm ((mem_crystal ..).mpr hc) ((mem_crystal ..).mpr hd)]
    exact pair_history_iff_hit ha hb hd hc hab (Ne.symm hcd) u v n

/-- Between pairs of distinct sites, a chain gives unequal deletion totals
at some length at most four times the scale.
-/
theorem Chain.history_ne (h : Chain m a b c d) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ i ≤ 4*m, deletedPair m a b i ≠ deletedPair m c d i := by
  have r := h.compare
  by_contra! eq
  have hit := (r.matched.history_iff_hit r.ha r.hb r.hc r.hd hab hcd _).mp eq
  exact r.signal_lt.ne (signal_eq hit).symm

/-- The strict signal change along a chain rules out membership in a common pair orbit. -/
theorem Chain.different_orbits (h : Chain m a b c d) : ¬ PairOrbit m a b c d := by
  have r := h.compare
  intro o
  exact r.signal_lt.ne (signal_invariant o r.ha r.hb _).symm

/-- First remaining question, recovery of the unordered endpoint labels. -/
def RecoversEndpoints (m n : ℕ) : Prop :=
  ∀ a b c d, Inside m a → Inside m b → Inside m c → Inside m d →
    a ≠ b → c ≠ d → (∀ i ≤ n, deletedPair m a b i = deletedPair m c d i) →
    Matched a b c d

/-- Second remaining question, recognizing an incomparable matched pair
using only ordinary cross walks on the intact parent graph. -/
def DetectsIncomparable (m n : ℕ) : Prop :=
  ∀ a b c d, Inside m a → Inside m b → Inside m c → Inside m d →
    a ≠ b → c ≠ d → Matched a b c d → ¬Chain m a b c d → ¬Chain m c d a b →
    (∀ i ≤ n, (crystal m).hit b i a = (crystal m).hit d i c) → PairOrbit m a b c d

/-- At or above the chain threshold, detection is equivalent to endpoint recovery plus detection on
incomparable matched pairs. -/
theorem detects_iff_residual (hm : 0 < m) (hn : 4*m ≤ n) :
    PairDetects m n ↔ RecoversEndpoints m n ∧ DetectsIncomparable m n := by
  constructor
  · intro test
    constructor
    · intro a b c d ha hb hc hd hab hcd eq
      obtain ⟨s,e⟩ := (pair_iff_signed hm ha hb).mp (test a b c d ha hb hc hd hab hcd eq)
      rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Matched,key_operate]
    · intro a b c d ha hb hc hd hab hcd km _ _ hit
      exact test a b c d ha hb hc hd hab hcd ((km.history_iff_hit ha hb hc hd hab hcd _).mpr hit)
  · rintro ⟨labels,rest⟩ a b c d ha hb hc hd hab hcd eq
    -- Endpoint recovery supplies the matching needed to pass between deleted totals and intact cross
    -- walks.
    have km := labels a b c d ha hb hc hd hab hcd eq
    refine rest a b c d ha hb hc hd hab hcd km ?_ ?_
      ((km.history_iff_hit ha hb hc hd hab hcd _).mp eq)
    · intro h
      obtain ⟨i,hi,ne⟩ := h.history_ne hab hcd
      exact ne (eq i (hi.trans hn))
    · intro h
      obtain ⟨i,hi,ne⟩ := h.history_ne hcd hab
      exact ne (eq i (hi.trans hn)).symm

end Synergetics.Vacancy.Wave

