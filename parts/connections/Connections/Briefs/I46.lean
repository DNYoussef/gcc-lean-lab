import Mathlib

/-!
# Minimum number of bases, arithmetic half (ideas ledger I46, Shang)

Ledger row I46: `7 (m - 2) >= 63` forces `m >= 11`. Here `m` is a natural number of bases
and `-` is truncated subtraction (harmless: a truncated value 0 gives `0 >= 63`, false).

Proved: any `m` with `63 <= 7 * (m - 2)` has `m >= 11`, and 11 is the least such `m`. The
least-value result checks that 11 itself satisfies the inequality and then applies the lower
bound.

Idea: `7 (m - 2) >= 63` means `m - 2 >= 9` (divide by 7), so `m >= 11`; for m = 11, `7 * 9 = 63`. Both
facts are linear arithmetic over the natural numbers. The reference concerns the proposed
existence argument.

NOT proved: the generic-existence half (that some set of `m` bases, argued from 9 mutually
unbiased bases in dimension 8, actually achieves the property). Two orthonormal bases are mutually
unbiased if every squared absolute inner product between a vector of one and a vector of the other
is 1/8 in dimension 8. Nothing here touches quantum
information; it is the arithmetic inequality only.

References.

* [Bandyopadhyay2001] S. Bandyopadhyay, P. O. Boykin, V. Roychowdhury, F. Vatan,
  "A new
  proof for the existence of mutually unbiased bases", 2001, arXiv:quant-ph/0103162.
  Theorem 3.5: at most d + 1 mutually unbiased bases exist in any dimension d. Section 4.3
  uses Theorem 4.4 to reach d + 1 in prime power dimension, and its example for d = 8 gives 9 bases.
  These bases are context for the unproved existence argument; the theorems in
  this file are arithmetic only.
-/

namespace Connections.Briefs

/-- Any natural number m with `63 <= 7 * (m - 2)` is at least 11 (truncated subtraction is harmless:
if m <= 2 the right side is 0). -/
theorem bases_ge_eleven (m : Nat) (h : 63 <= 7 * (m - 2)) : 11 <= m := by omega

/-- 11 is the least natural number satisfying `63 <= 7 * (m - 2)`: it satisfies it (`7 * 9 = 63`, checked
by `decide`) and every solution is at least 11 by `bases_ge_eleven`. -/
theorem bases_isLeast_eleven : IsLeast {m : Nat | 63 <= 7 * (m - 2)} 11 :=
  And.intro (by decide) (fun m hm => bases_ge_eleven m hm)

end Connections.Briefs
