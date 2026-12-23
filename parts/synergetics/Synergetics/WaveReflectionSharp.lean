import Synergetics.WaveReflectionChain
import Synergetics.TwistSharp

/-!
# Sharp threshold for the reflection-comparable part of the problem

At positive scale, the east-west examples attain the universal 4m bound
for reflection chains. The delayed quarter turns have equal quadrance, so
neither comparison is possible. From scale seven onward they give the
revised lower bound even for incomparable matched pairs.

At positive scale, four times the scale is the least cutoff that works
for every chain-comparable pair of proper two-site deletions. The lower
bound in `detects_chains_iff` uses two pairs with the same eastern endpoint.
Their deletion totals agree at all shorter lengths.

The reflection argument in [White2016], Theorem 1,
orders walk probabilities on a Coxeter group. The
group deletion formula in [SunEtAl2021], Lemma 3,
relates lost walks to the intact graph. Neither comparison
sets the cutoff here. At scale seven and above the two
quarter turns have equal squared separation and admit
no chain in either direction. The result
`detects_iff_sharp_residual` still requires endpoint
recovery and a test for incomparable matched pairs.

References
[White2016] Graham White.
The weak Bruhat order for random walks on Coxeter groups.
Preprint, version 1, 2016. arxiv:1611.04098

[SunEtAl2021] Yang Sun, Wei Zhao and Junjie Zhou.
Structural Interventions in Networks.
Preprint, version 2, 2021. arxiv:2101.12420
-/

set_option autoImplicit false
namespace Synergetics.Vacancy.Wave
open FCC Coxeter
open Coxeter.Frame (quadrance)

variable {m n : ℕ}

/-- Every comparison of two proper vacancy pairs is resolved by time n. -/
def DetectsChains (m n : ℕ) : Prop :=
  ∀ a b c d, Chain m a b c d → a ≠ b → c ≠ d →
    ∃ i ≤ n, deletedPair m a b i ≠ deletedPair m c d i

/-- Reflecting the western endpoint across the second coordinate plane produces the opposite endpoint.
-/
theorem east_chain (hm : 0 < m) : Chain m (east m) (west m) (east m) (opposite m) := by
  have h : 0 < (m : ℤ) := by omega
  exact Chain.flipIn s₁ (east_inside m) (west_inside m) h h

/-- At positive scale the chain test succeeds exactly from four times the scale onward. -/
theorem detects_chains_iff (hm : 0 < m) : DetectsChains m n ↔ 4*m ≤ n := by
  constructor
  · intro test
    by_contra! less
    have hw : east m ≠ west m := by simp only [east,west,ne_eq,Prod.mk.injEq]; omega
    have ho : east m ≠ opposite m := by simp only [east,opposite,ne_eq,Prod.mk.injEq]; omega
    -- The proposed test would have to separate these pairs while their totals still agree.
    obtain ⟨i,hi,ne⟩ := test _ _ _ _ (east_chain hm) hw ho
    exact ne (pair_tie hm (hi.trans_lt less))
  · intro hn a b c d h hab hcd
    obtain ⟨i,hi,ne⟩ := h.history_ne hab hcd
    exact ⟨i,hi.trans hn,ne⟩

/-- Split detection into the chain test, recovery of endpoint labels and the remaining incomparable
case. -/
theorem detects_iff_three (hm : 0 < m) :
    PairDetects m n ↔ DetectsChains m n ∧ RecoversEndpoints m n ∧ DetectsIncomparable m n := by
  rw [detects_chains_iff hm]
  by_cases hn : 4*m ≤ n
  · exact ⟨fun test => ⟨hn,(detects_iff_residual hm hn).mp test⟩,
      fun h => (detects_iff_residual hm hn).mpr h.2⟩
  · exact iff_of_false (pair_lower_bound hm (Nat.lt_of_not_ge hn)) (fun h => hn h.1)

/-- At `pairDepth` the chain test has passed, leaving the other two conditions. -/
theorem detects_iff_sharp_residual (hm : 0 < m) :
    PairDetects m (pairDepth m) ↔
      RecoversEndpoints m (pairDepth m) ∧ DetectsIncomparable m (pairDepth m) :=
  detects_iff_residual hm (Nat.le_max_left _ _)

open Twist

/-- The two quarter turns have the same squared distance from the start. -/
theorem quarter_equal_quadrance (m a : ℕ) :
    quadrance (Twist.start m a) (target m a) = quadrance (Twist.start m a) (other m a) := by
  simp only [quadrance,Twist.start,target,other]
  ring

/-- From scale seven, every smaller cutoff than `pairDepth` misses a matched incomparable pair. -/
theorem incomparable_lower_bound (hm : 7 ≤ m) (hn : n < pairDepth m) :
    ¬ DetectsIncomparable m n := by
  obtain ⟨a,s,h⟩ := valid_exists hm
  obtain ⟨hp,hq,hr,hpq,hpr⟩ := sites h
  have eq := quarter_equal_quadrance m a
  have t : n < first m := by unfold pairDepth first at *; omega
  intro test
  -- Equal squared separation rules out both directions of strict comparison.
  exact Twist.different_pairs h (test _ _ _ _ hp hq hp hr hpq hpr
    (.inl ⟨rfl,same_key m a⟩)
    (fun c => c.compare.farther.ne eq)
    (fun c => c.compare.farther.ne eq.symm)
    (fun i hi => hits_before h (hi.trans_lt t)))

end Synergetics.Vacancy.Wave

