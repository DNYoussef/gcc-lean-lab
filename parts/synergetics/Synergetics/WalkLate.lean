import Synergetics.WalkExtra
import Synergetics.WalkTwoWalls

/-!
# Separation one round after the two-wall tie

At step k+2 an extra face can exclude walks only at slack k+1. If both
square-side slacks equal k+1, equality of the pair sums and the lower bounds
force both diagonal-side slacks to equal k+1 as well. Thus the square side
has at most one more face contributing a loss than the diagonal side.

At length k plus one the two basic windows have equal counts.
One step later the square window has the larger count. Could
the extra faces erase its advantage? In `late_diff` both pairs
of extra slacks are ordered, each entry is at least k plus one,
and the pair sums are equal. At most one more face can begin
to cost walks on the square side. Its cost is too small.

[Koutschan2013], Section 1.2, gives the ambient steps. The gap
and the individual losses used here come from WalkTwoWalls
and WalkExtra for these restricted walks.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164
-/

set_option autoImplicit false
namespace Synergetics.FCC.History

/-- One round after the tie the counts differ even after charging every extra face
that can first exclude walks in this round. -/
theorem late_diff (k : Nat) (u v r s : Int)
    (hu : (k:Int)+1 ≤ u) (hv : u ≤ v) (hr : (k:Int)+1 ≤ r) (hs : r ≤ s)
    (equation : u+v = r+s) :
    stay (k+2) (sqPlus k u v) ≠ stay (k+2) (diagPlus k r s) := by
  -- Only faces with the least allowed slack contribute a loss in this round.
  have count : (if u = (k:Int)+1 then 1 else 0) + (if v = (k:Int)+1 then 1 else 0) ≤
      ((if r = (k:Int)+1 then 1 else 0) + (if s = (k:Int)+1 then 1 else 0) : Nat) + 1 := by
    split <;> split <;> split <;> split <;> omega
  -- Compare this possible excess loss with the gap for the two basic windows.
  have h := late_gap (k := k) count
  have sqCount := sq_extra k u v hu hv
  have diagCount := diag_extra k r s hr hs
  have original := two_late k
  omega

end Synergetics.FCC.History
