import Synergetics.TwistBase

/-! # Opposite quarter-turn vacancy pairs

These formulas give integer triples for every `m` and `a`. The transverse pair
`(a,1)` turns to `(-1,a)` or `(1,-a)`. The three coordinate sums all have the
parity of `a+1`, so these are sites in the even-sum FCC lattice exactly when
`a` is odd. The type `FCC.Point` itself does not impose this restriction. -/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC

def start (m a : Nat) : FCC.Point := (2*(m:Int),(a:Int),1)
def target (m a : Nat) : FCC.Point := (-2*(m:Int)+2,-1,(a:Int))
def other (m a : Nat) : FCC.Point := (-2*(m:Int)+2,1,-(a:Int))

end Synergetics.Vacancy.Twist
