import Synergetics.JointRecovery
import Synergetics.DoubleRenewalFar

/-!
# The two outstanding claims, stated without assuming either one

A full resolution of both at every positive scale is equivalent to
three narrower statements about individual crossings, endpoint recovery
and incomparable orientations. Axial endpoints are excluded in the last.

The proposed two-site threshold is already necessary.
To prove sufficiency, `sharp_pair_reduction` leaves two
tasks. Recover the unordered endpoint labels, then separate
matched pairs with no axial endpoint and no reflection
chain in either direction. The second test uses walks
between the two sites on the intact graph.

[FuhlbruckEtAl2024], Lemma 2.4, concerns removal of one
vertex. For a group of vertices [SunEtAl2021], Lemma 3,
uses a first-entry expansion. Here `Matched.history_iff_hit`
compares the deletion histories of matched pairs by counting
walks between endpoints. The equivalences below leave both
remaining tests for `PairConjecture` to be proved.

References
[SunEtAl2021] Yang Sun, Wei Zhao and Junjie Zhou.
Structural Interventions in Networks.
Preprint, version 2, 2021. arxiv:2101.12420

[FuhlbruckEtAl2024] Frank Fuhlbruck, Johannes Kobler, Oleg Verbitsky and Maksim Zhukovskii.
Gathering Information about a Graph by Counting Walks from a Single Vertex.
Preprint, version 2, 2024. arxiv:2409.03690
-/
set_option autoImplicit false
namespace Synergetics.Vacancy
open FCC Wave
variable {m n : ℕ}

/-- Exact all-depth form of the corrected two-deletion history claim. -/
def SharpPair (m : ℕ) : Prop := ∀ n, PairDetects m n ↔ pairDepth m ≤ n
/-- Ask whether the proposed pair-history threshold is exact at every positive scale. -/
def PairConjecture : Prop := ∀ m, 0 < m → SharpPair m

/-- Single *global* total after deleting two sites, a stronger possible test. -/
def PairTerminal (m n : ℕ) : Prop :=
  ∀ a b c d, Inside m a → Inside m b → Inside m c → Inside m d →
    a ≠ b → c ≠ d → deletedPair m a b n = deletedPair m c d n → PairOrbit m a b c d

/-- Agreement throughout the history includes agreement at its last length. -/
theorem PairTerminal.history (h : PairTerminal m n) : PairDetects m n :=
  fun a b c d ha hb hc hd ab cd e => h a b c d ha hb hc hd ab cd (e n le_rfl)

/-- Even a test using only one length cannot succeed below the pair-history lower bound. -/
theorem terminal_necessary (hm : 0 < m) (h : PairTerminal m n) : pairDepth m ≤ n :=
  le_of_not_gt fun lt => pair_lower_bound_revised hm lt h.history

/-- At positive scale the lower bound and monotonicity leave just sufficiency at `pairDepth` to check.
-/
theorem sharp_pair_iff (hm : 0 < m) : SharpPair m ↔ PairDetects m (pairDepth m) := by
  constructor
  · intro h
    exact (h _).mpr le_rfl
  intro h n
  -- Below the proposed threshold use the obstruction, and above it restrict the history.
  refine ⟨fun test => le_of_not_gt (fun lt => pair_lower_bound_revised hm lt test),?_⟩
  intro hn a b c d ha hb hc hd ab cd e
  exact h a b c d ha hb hc hd ab cd (fun i hi => e i (hi.trans hn))

/-- The residual relative orientation problem is posed on the intact graph. -/
def NonaxialCross (m n : ℕ) : Prop :=
  ∀ a b c d, Inside m a → Inside m b → Inside m c → Inside m d →
    a ≠ b → c ≠ d → Matched a b c d → ¬ Axial a → ¬ Axial b →
    ¬ Chain m a b c d → ¬ Chain m c d a b →
    (∀ i ≤ n, (crystal m).hit b i a = (crystal m).hit d i c) → PairOrbit m a b c d

/-- Once four times the positive scale is available, the incomparable test can omit pairs with an axial
site. -/
theorem nonaxial_iff (hm : 0 < m) (hn : 4*m ≤ n) :
    DetectsIncomparable m n ↔ NonaxialCross m n := by
  constructor
  · exact fun h a b c d ha hb hc hd ab cd k _ _ => h a b c d ha hb hc hd ab cd k
  intro test a b c d ha hb hc hd ab cd k l r cross
  -- For matched pairs, equal cross-walk counts through n imply equal deletion totals through n.
  have totals := (k.history_iff_hit ha hb hc hd ab cd n).mpr cross
  by_cases x : Axial a
  · exact (axial_detection hm ha hb hc hd ab cd x k).2.mpr
      (fun i hi => totals i (hi.trans hn))
  by_cases y : Axial b
  -- Exchange the two sites, keeping the unordered label match and the same deletion totals.
  · have k' : Matched b a c d := by unfold Matched at *; tauto
    have o := (axial_detection hm hb ha hc hd (Ne.symm ab) cd y k').2.mpr (by
      intro i hi
      exact ((crystal m).pair_symm b a i).trans (totals i (hi.trans hn)))
    obtain ⟨f,g,hf,hg,e⟩ := o
    exact ⟨f,g,hf,hg,by tauto⟩
  exact test a b c d ha hb hc hd ab cd k x y l r cross

/-- Reduce the exact threshold to endpoint recovery and a cross-walk test for nonaxial incomparable
pairs. -/
theorem sharp_pair_reduction (hm : 0 < m) :
    SharpPair m ↔ RecoversEndpoints m (pairDepth m) ∧ NonaxialCross m (pairDepth m) := by
  rw [sharp_pair_iff hm,detects_iff_sharp_residual hm,nonaxial_iff (n := pairDepth m) hm (Nat.le_max_left _ _)]

/-- Combine the outstanding single-site comparisons with the two remaining pair tests. -/
theorem joint_reduction (hm : 0 < m) :
    Sharp m ∧ SharpPair m ↔
    (∀ u v : Key, Canonical m u → Canonical m v → FarCrossing m u v →
      quotient m (depth m) u ≠ quotient m (depth m) v) ∧
    RecoversEndpoints m (pairDepth m) ∧ NonaxialCross m (pairDepth m) := by
  rw [sharp_iff_far hm,sharp_pair_reduction hm]

/-- Shifting to a larger intact crystal is a different observation model. -/
theorem probe_reduction (hm : 0 < m) :
    PairDetects m n ↔ ∀ a b c d, Inside m a → Inside m b → Inside m c → Inside m d →
    a ≠ b → c ≠ d → (∀ i ≤ n, deletedPair m a b i = deletedPair m c d i) →
    Probe.unordered m a b = Probe.unordered m c d := by
  refine ⟨fun h a b c d ha hb hc hd ab cd e => ?_, fun h a b c d ha hb hc hd ab cd e => ?_⟩
  · exact (Probe.unordered_iff_orbit hm ha hb hc hd).mpr (h a b c d ha hb hc hd ab cd e)
  · exact (Probe.unordered_iff_orbit hm ha hb hc hd).mp (h a b c d ha hb hc hd ab cd e)

end Synergetics.Vacancy
