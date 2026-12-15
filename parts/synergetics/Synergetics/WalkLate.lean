import Synergetics.WalkExtra
import Synergetics.WalkTwoWalls

/-!
# Separation one round after the two-wall tie

The sums of the two extra face slacks agree. If both extra faces are
reachable in the square case, both must also be reachable in the diagonal
case. Hence the excess number of extra faces is at most one.
-/

set_option autoImplicit false
namespace Synergetics.FCC.History

/-- A tie between a square and a diagonal first exit is broken at the
next round, including the effects of all faces newly reachable then. -/
theorem late_diff (k : Nat) (u v r s : Int)
    (hu : (k:Int)+1 ≤ u) (hv : u ≤ v) (hr : (k:Int)+1 ≤ r) (hs : r ≤ s)
    (equation : u+v = r+s) :
    stay (k+2) (sqPlus k u v) ≠ stay (k+2) (diagPlus k r s) := by
  have count : (if u = (k:Int)+1 then 1 else 0) + (if v = (k:Int)+1 then 1 else 0) ≤
      ((if r = (k:Int)+1 then 1 else 0) + (if s = (k:Int)+1 then 1 else 0) : Nat) + 1 := by
    split <;> split <;> split <;> split <;> omega
  have h := late_gap (k := k) count
  have sqCount := sq_extra k u v hu hv
  have diagCount := diag_extra k r s hr hs
  have original := two_late k
  omega

end Synergetics.FCC.History
