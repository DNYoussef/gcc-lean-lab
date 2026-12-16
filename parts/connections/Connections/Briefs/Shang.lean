import Mathlib

/-!
# Loss margin (Shang brief, Physics-Briefs.zip)

Source: Physics-Briefs.zip, Shang, Lean/Extension.lean (`loss_margin`, "proposed, not
compiled"), read against Shang-Proofs/Decoder.md.

Reading of the letters (from Decoder.md): `b` is `sum |f|` over all line readings of a
candidate difference `f`; `a` is the mass of the 10 largest readings and `s` the mass of the
11 largest. The certified bound is `a <= 5b/12` (CheckLAD.log: the 10 largest carry at most
5/12), and the sorted-average step gives `10 s <= 11 a`. Then an 11-entry corrupted set `B`
has `sum_B |f| <= s`, so `b - 2 s`, which the decoder argument uses as a lower bound on the
residual-loss increase, is at least `b/12`. That margin is strictly positive only when `b > 0`;
the theorem itself allows `a = b = s = 0`.

As a Lean statement this is plain linear arithmetic on three reals. It has no tie to
tomography beyond the hypotheses, which are assumed here, not derived: the `5/12` bound rests
on the external certificate (LAD.json), and `10 s <= 11 a` on sorting. It is only the last
arithmetic step of the exact-recovery argument. Not a corollary of a repo theorem.

References (checked 2026-12-16 at the arXiv abstract page).

* Exact recovery by l1 (least absolute deviation) decoding when the number
  of arbitrary corruptions is not too large: E. Candes and T. Tao, "Decoding
  by Linear Programming", arXiv:math/0502327. The Shang brief's certificate
  bounds the mass of the ten largest readings by five twelfths of the total
  absolute mass. `loss_margin` proves the arithmetic consequence of that
  bound and the sorting inequality.
-/

namespace Connections.Briefs

theorem loss_margin {a b s : Real} (h : 12 * a <= 5 * b) (hs : 10 * s <= 11 * a) :
    b / 12 <= b - 2 * s := by linarith

end Connections.Briefs
