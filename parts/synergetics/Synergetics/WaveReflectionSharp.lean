import Synergetics.WaveReflectionChain
import Synergetics.TwistSharp

/-!
# Sharp threshold for the reflection-comparable part of the problem

The east-west examples attain the universal 4m bound for reflection
chains. The delayed quarter turns have equal quadrance, so neither
comparison is possible. They force the full revised lower bound even
on the remaining problem of incomparable matched pairs.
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

theorem east_chain (hm : 0 < m) : Chain m (east m) (west m) (east m) (opposite m) := by
  have h : 0 < (m : ℤ) := by omega
  exact Chain.flipIn s₁ (east_inside m) (west_inside m) h h

theorem detects_chains_iff (hm : 0 < m) : DetectsChains m n ↔ 4*m ≤ n := by
  constructor
  · intro test
    by_contra! less
    have hw : east m ≠ west m := by simp only [east,west,ne_eq,Prod.mk.injEq]; omega
    have ho : east m ≠ opposite m := by simp only [east,opposite,ne_eq,Prod.mk.injEq]; omega
    obtain ⟨i,hi,ne⟩ := test _ _ _ _ (east_chain hm) hw ho
    exact ne (pair_tie hm (hi.trans_lt less))
  · intro hn a b c d h hab hcd
    obtain ⟨i,hi,ne⟩ := h.history_ne hab hcd
    exact ⟨i,hi.trans hn,ne⟩

theorem detects_iff_three (hm : 0 < m) :
    PairDetects m n ↔ DetectsChains m n ∧ RecoversEndpoints m n ∧ DetectsIncomparable m n := by
  rw [detects_chains_iff hm]
  by_cases hn : 4*m ≤ n
  · exact ⟨fun test => ⟨hn,(detects_iff_residual hm hn).mp test⟩,
      fun h => (detects_iff_residual hm hn).mpr h.2⟩
  · exact iff_of_false (pair_lower_bound hm (Nat.lt_of_not_ge hn)) (fun h => hn h.1)

theorem detects_iff_sharp_residual (hm : 0 < m) :
    PairDetects m (pairDepth m) ↔
      RecoversEndpoints m (pairDepth m) ∧ DetectsIncomparable m (pairDepth m) :=
  detects_iff_residual hm (Nat.le_max_left _ _)

open Twist

theorem quarter_equal_quadrance (m a : ℕ) :
    quadrance (Twist.start m a) (target m a) = quadrance (Twist.start m a) (other m a) := by
  simp only [quadrance,Twist.start,target,other]
  ring

theorem incomparable_lower_bound (hm : 7 ≤ m) (hn : n < pairDepth m) :
    ¬ DetectsIncomparable m n := by
  obtain ⟨a,s,h⟩ := valid_exists hm
  obtain ⟨hp,hq,hr,hpq,hpr⟩ := sites h
  have eq := quarter_equal_quadrance m a
  have t : n < first m := by unfold pairDepth first at *; omega
  intro test
  exact Twist.different_pairs h (test _ _ _ _ hp hq hp hr hpq hpr
    (.inl ⟨rfl,same_key m a⟩)
    (fun c => c.compare.farther.ne eq)
    (fun c => c.compare.farther.ne eq.symm)
    (fun i hi => hits_before h (hi.trans_lt t)))

end Synergetics.Vacancy.Wave

