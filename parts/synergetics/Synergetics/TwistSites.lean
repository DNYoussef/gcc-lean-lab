import Synergetics.TwistBase

/-! # Opposite quarter-turn vacancy pairs -/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC

def start (m a : Nat) : FCC.Point := (2*(m:Int),(a:Int),1)
def target (m a : Nat) : FCC.Point := (-2*(m:Int)+2,-1,(a:Int))
def other (m a : Nat) : FCC.Point := (-2*(m:Int)+2,1,-(a:Int))

end Synergetics.Vacancy.Twist
