import Mathlib

/-!
# Minimum number of bases, arithmetic half (ideas ledger I46, Shang)

Ledger row I46: `7 (m - 2) >= 63` forces `m >= 11`. Here `m` is a natural number of bases
and `-` is truncated subtraction (harmless: a truncated value 0 gives `0 >= 63`, false).

Proved: any `m` with `63 <= 7 * (m - 2)` has `m >= 11`, and 11 is the least such `m`. The least-value result checks that 11 itself satisfies the
inequality and then applies the lower bound.

NOT proved: the generic-existence half (that some set of `m` bases, argued from 9 mutually
unbiased bases in dimension 8, actually achieves the property). Nothing here touches quantum
information; it is the arithmetic inequality only.
-/

namespace Connections.Briefs

theorem bases_ge_eleven (m : Nat) (h : 63 <= 7 * (m - 2)) : 11 <= m := by omega

theorem bases_isLeast_eleven : IsLeast {m : Nat | 63 <= 7 * (m - 2)} 11 :=
  And.intro (by decide) (fun m hm => bases_ge_eleven m hm)

end Connections.Briefs
