import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Explicit midpoint under affine changes of time and state. -/
namespace Connections.AffineTransfer

structure Change where
  scale : Real
  shift : Real
  nz : Ne scale 0

noncomputable def map (A : Change) (x : Real) := A.scale*x + A.shift
noncomputable def undo (A : Change) (u : Real) := (u-A.shift)/A.scale

theorem inverse (A : Change) (x : Real) :
    undo A (map A x) = x /\ map A (undo A x) = x := by
  have h := A.nz
  unfold undo map
  constructor <;> field_simp <;> ring

abbrev Field := Real -> Real -> Real

/-- The derivative in the new time units includes the inverse time factor. -/
def Related (T S : Change) (f g : Field) : Prop :=
  forall x y, T.scale * g (map T x) (map S y) = S.scale * f x y

noncomputable def stage (f : Field) (x y h : Real) := y + h/2 * f x y
noncomputable def step (f : Field) (x y h : Real) :=
  y + h * f (x+h/2) (stage f x y h)

variable {T S : Change} {f g : Field}

theorem stage_map (r : Related T S f g) (x y h : Real) :
    stage g (map T x) (map S y) (T.scale*h) = map S (stage f x y h) := by
  unfold stage
  have a := r x y
  unfold map at *
  linear_combination h/2 * a

theorem step_map (r : Related T S f g) (x y h : Real) :
    step g (map T x) (map S y) (T.scale*h) = map S (step f x y h) := by
  unfold step
  rw [stage_map r, show map T x + T.scale*h/2 = map T (x+h/2) by unfold map; ring]
  have a := r (x+h/2) (stage f x y h)
  unfold map at *
  linear_combination h * a

/-- Start at x,y and follow any finite list of signed time increments. -/
noncomputable def run (f : Field) (x y : Real) : List Real -> Real
  | [] => y
  | h :: hs => run f (x+h) (step f x y h) hs

theorem run_map (r : Related T S f g) (x y : Real) (hs : List Real) :
    run g (map T x) (map S y) (hs.map fun h => T.scale*h) = map S (run f x y hs) := by
  induction hs generalizing x y with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.map_cons, run, step_map r]
    rw [show map T x + T.scale*h = map T (x+h) by unfold map; ring]
    exact ih _ _


/-- The drag example clock fixes the start time 0.42. -/
noncomputable def clock : Change := Change.mk 2.01 (0.42*(1-2.01)) (by norm_num)
noncomputable def state : Change := Change.mk (1/2) 1.005 (by norm_num)
noncomputable def drag : Field := fun _ y => 0.21*(2.01^2-y^2)
noncomputable def growth : Field := fun _ v => 0.42*v*(1-v/2.01)

theorem bridge : Related clock state drag growth := by
  intro x y
  unfold clock state drag growth map
  norm_num
  ring

/-- Copying the old field into the new coordinates already breaks the first stage. -/
theorem wrongField :
    Ne (stage drag (map clock 0.42) (map state 1.005) (clock.scale*1.55))
      (map state (stage drag 0.42 1.005 1.55)) := by
  norm_num [stage, clock, state, map, drag]

/-- Check the trip coordinates independently of the autonomous fields. -/
theorem trip :
    map clock 0.42 = 0.42 /\ map clock 1.97 = 3.5355 /\ map state 1.005 = 1.5075 := by
  norm_num [map, clock, state]

end Connections.AffineTransfer
