import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- A coalition fixes its membership throughout a deviation. Values,
   flow rewards and terminal offers use common date-zero units.
   Terminal offers cover both takeover alone and takeover plus expansion.
   Resumption includes compliance all the way to the horizon. -/
set_option autoImplicit false
noncomputable section
namespace Sol.Coalition

variable {State Group : Type}
structure Game (State Group : Type) where
  value : Group -> State -> Real
  move : Group -> State -> Real -> State -> Prop
  offer : Group -> State -> Real -> Prop

variable (g : Game State Group) (c : Group)

inductive Plan : State -> Real -> Prop where
  | resume (x : State) : Plan x (g.value c x)
  | take {x : State} {u : Real} : g.offer c x u -> Plan x u
  | later {x y : State} {u v : Real} :
      g.move c x u y -> Plan y v -> Plan x (u+v)

def localTest (x : State) :=
  (forall u, g.offer c x u -> u <= g.value c x) /\
  (forall u y, g.move c x u y -> u + g.value c y <= g.value c x)

-- Provided the reference value is attained by the prescribed policy,
-- this checks against every finite change of course, at every state.
theorem noBlockIff :
    (forall x u, Plan g c x u -> u <= g.value c x) <->
    forall x, localTest g c x := by
  constructor
  . intro all x
    exact And.intro (fun _ h => all x _ (.take h))
      (fun _ y h => all x _ (.later h (.resume y)))
  . intro pass x u plan
    induction plan with
    | resume => exact le_rfl
    | take h => exact (pass _).1 _ h
    | later h _ ih => exact le_trans (add_le_add le_rfl ih) ((pass _).2 _ _ h)

-- p is success probability, X captured prize, L loss on failure.
-- A coercive plan can also retain a fraction r of peaceful value V.
-- D is the additional present value of evidence lost under control.
def surplus (V p X L r D : Real) :=
  V - (p*X - (1-p)*L + r*V - D)

theorem threshold (V p X L r D : Real) (positive : 0 < X+L) :
    0 < surplus V p X L r D <-> p < ((1-r)*V+L+D)/(X+L) := by
  have eq : ((1-r)*V+L+D)/(X+L)*(X+L) = (1-r)*V+L+D := by field_simp
  conv_rhs => rw [<- mul_lt_mul_iff_of_pos_right positive, eq]
  unfold surplus
  constructor <;> intro h <;> linarith

-- EXIT HELPS ONLY TO THE EXTENT THAT IT CANNOT BE COMBINED WITH CONTROL.
theorem expansion (V p X L r D gain : Real) :
    surplus (V+gain) p X L r D - surplus V p X L r D = (1-r)*gain := by
  unfold surplus
  ring

theorem both (V p X L D : Real) :
    surplus V p X L 1 D = D - (p*X - (1-p)*L) := by
  unfold surplus
  ring

-- Re-entry can change both opportunity and the contest odds.
theorem returnTest (V p X L r D gain jump : Real) :
    surplus V p X L r D < surplus (V+gain) (p+jump) X L r D <->
    jump*(X+L) < (1-r)*gain := by
  unfold surplus
  constructor <;> intro h <;> linarith

-- The retained share can depend on the outcome of the contest.
def retained (p win lose : Real) := p*win + (1-p)*lose

theorem successOnly (V p X L D gain : Real) :
    surplus (V+gain) p X L (retained p 1 0) D -
      surplus V p X L (retained p 1 0) D = (1-p)*gain := by
  rw [expansion]
  simp [retained]

end Sol.Coalition
