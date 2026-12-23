
import Synergetics.WalkHistory
import Synergetics.WalkResidual

/-! # Necessary conditions for a collision of the final unweighted counts

Incomparable pairs are separated early. A scalar collision requires their
counts to become equal again. This implication does not assume a fixed
ordering of unequal counts.

For positive m, suppose two distinct sorted keys have the same
single count at or beyond the history threshold. Then neither
dominates the other in all three prefix sums. They must already
have differed at an earlier length s. Twice s plus the larger
leading coordinate is at most three times m plus two.

Thus `sharp_iff_no_return` reduces sharp separation by the last
count to ruling out a return to equality. It leaves this condition
to prove. Compare the sequence test in [FuhlbruckEtAl2024],
Theorem 5.1, which concerns the number of entries needed to
compare complete histories.

References
[FuhlbruckEtAl2024] Frank Fuhlbruck, Johannes Kobler, Oleg Verbitsky and Maksim Zhukovskii.
Gathering Information about a Graph by Counting Walks from a Single Vertex.
Preprint, version 2, 2024. arxiv:2409.03690
-/
set_option autoImplicit false
namespace Synergetics.FCC
variable {m t : Nat} {p q : Key}

/-- An upper bound on the first difference for incomparable pairs. -/
theorem crossing_early (hp : Canonical m p) (hq : Canonical m q) (hc : Crossing p q) :
    ∃ s ≤ depth m, 2*s + max p.1 q.1 ≤ 3*m + 2 ∧ quotient m s p ≠ quotient m s q := by
  have ne : p ≠ q := by
    intro he
    subst q
    exact hc.2.1 ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  -- Apply the history witness with its extra range condition.
  obtain ⟨s,⟨hs,bound⟩,diff,_⟩ := History.witness_range hp hq ne
  unfold Crossing PrefixLE at hc
  have u := bound (by omega)
  refine ⟨s,hs,?_,?_⟩
  · omega
  · rw [quotient_on_key hp,quotient_on_key hq]
    exact diff

/-- Any accidental equality from the target round onward forces a strictly
earlier separation of the two sites within a peak-dependent time bound. -/
theorem collision_requires_return (hm : 0 < m) (ht : depth m ≤ t)
    (hp : Canonical m p) (hq : Canonical m q) (hn : p ≠ q)
    (eq : quotient m t p = quotient m t q) :
    (Crossing p q ∨ Crossing q p) ∧
    ∃ s < t, 2*s + max p.1 q.1 ≤ 3*m + 2 ∧ quotient m s p ≠ quotient m s q := by
  -- Strict comparison rules out both orders of the prefix sums.
  have h₁ : ¬PrefixLE p q := fun h =>
    Nat.ne_of_lt (quotient_prefix_strict hm ht hp hq h hn) eq.symm
  have h₂ : ¬PrefixLE q p := fun h =>
    Nat.ne_of_lt (quotient_prefix_strict hm ht hq hp h hn.symm) eq
  have c := crossing_or_reverse h₁ h₂
  refine ⟨c,?_⟩
  -- Orient the incomparable pair and use the earlier separating length.
  rcases c with left|right
  · obtain ⟨s,hs,b,d⟩ := crossing_early hp hq left
    have hne : s ≠ t := fun e => d (e.symm ▸ eq)
    exact ⟨s,by omega,b,d⟩
  · obtain ⟨s,hs,b,d⟩ := crossing_early hq hp right
    have hne : s ≠ t := fun e => d (e.symm ▸ eq.symm)
    exact ⟨s,by omega,by omega,d.symm⟩

/-- Sharp separation is equivalent to the following implication for crossing canonical keys.
Equality at the terminal depth must imply agreement at all earlier lengths in the given range. -/
theorem sharp_iff_no_return (hm : 0 < m) :
    Sharp m ↔ ∀ p q : Key, Canonical m p → Canonical m q → Crossing p q →
      quotient m (depth m) p = quotient m (depth m) q →
      ∀ s < depth m, 2*s + max p.1 q.1 ≤ 3*m + 2 → quotient m s p = quotient m s q := by
  -- Reduce the terminal test to incomparable keys.
  rw [sharp_iff_crossing hm]
  constructor
  · intro hs p q hp hq c e
    exact False.elim (hs p q hp hq c e)
  · intro h p q hp hq hc eq
    have ne : p ≠ q := by
      intro he
      subst q
      exact hc.2.1 ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
    -- Their earlier difference contradicts the proposed agreement at every eligible length.
    obtain ⟨s,hs,b,d⟩ :=
      (collision_requires_return hm (Nat.le_refl _) hp hq ne eq).2
    exact d (h p q hp hq hc eq s hs b)

end Synergetics.FCC
