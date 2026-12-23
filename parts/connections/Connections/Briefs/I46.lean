import Mathlib

/-!
# Number of bases, arithmetic bound (ideas ledger I46, Shang)

Ledger row I46: `7 (m - 2) >= 63` forces `m >= 11`. Here `m` is a natural number of bases
and `-` is truncated subtraction (harmless: a truncated value 0 gives `0 >= 63`, false).

Proved: any `m` with `63 <= 7 * (m - 2)` has `m >= 11`, and 11 is the least such `m`. The
least-value result checks that 11 itself satisfies the inequality and then applies the lower
bound.

Idea: `7 (m - 2) >= 63` means `m - 2 >= 9` (divide by 7), so `m >= 11`; for m = 11, `7 * 9 = 63`. Both
facts are linear arithmetic over the natural numbers.

The inequality is a hypothesis. The file gives neither a derivation of that hypothesis
from a condition on bases nor a construction meeting such a condition. The cited nine
mutually unbiased bases in dimension eight are background for the proposed existence
argument. Nine bases fall short of the arithmetic threshold, since `7 * (9 - 2) = 49 < 63`.
Theorem 3.5 below bounds any mutually unbiased family in complex dimension eight by nine.
For any pair of the cited bases, squared inner product magnitudes between their vectors are 1/8.

References.

* [Bandyopadhyay2001] S. Bandyopadhyay, P. O. Boykin, V. Roychowdhury, F. Vatan,
  "A new proof for the existence of mutually unbiased bases", 2001, arXiv:quant-ph/0103162v3.
  Theorem 3.5 bounds the count by d + 1 in complex dimension d. Sect. 4.3 proves the
  prime-power construction using Theorem 4.4 and gives an example of 9 bases in dimension 8.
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
