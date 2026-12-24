import Connections.HingePath
import Connections.JointExit

/-! A report can suffice for a short turn but fail for a quarter turn. -/
namespace Connections.HingeInformation
open Connections.HingePath Connections.JointExit
noncomputable section

def place (up : Bool) : Point := if up then top else bottom

def readsAt (p : Point) := (sq A p, sq B p, sq C p)

theorem identical : readsAt (place true) = readsAt (place false) := by
  norm_num [place, readsAt, HingePath.sq, A, B, C, top, bottom]

/-- t is the sine of the angle traveled. The command specifies the
sense of rotation around AB, independent of the starting side. -/
def swing (up cmd : Bool) (t : Real) : Point :=
  (1, if cmd = up then -t else t,
    (if up then (1 : Real) else -1) * Real.sqrt (1-t^2))

/-- The standard x-axis turn with cosine c and signed sine s. -/
def turn (c s : Real) (p : Point) : Point :=
  (p.1, c * p.2.1 - s * p.2.2, s * p.2.1 + c * p.2.2)

theorem unitTurn (cmd : Bool) (t : Real) (ht : Set.Icc (0 : Real) 1 t) :
    (Real.sqrt (1-t^2))^2 + (if cmd then t else -t)^2 = 1 := by
  rw [Real.sq_sqrt (show 0 <= 1-t^2 by nlinarith [ht.1, ht.2])]
  split <;> linarith

theorem sameSense (up cmd : Bool) (t : Real) :
    swing up cmd t = turn (Real.sqrt (1-t^2)) (if cmd then t else -t) (place up) := by
  cases up <;> cases cmd <;> simp [swing, turn, place, top, bottom]

theorem begins (up cmd : Bool) : swing up cmd 0 = place up := by
  cases up <;> cases cmd <;> norm_num [place, swing, top, bottom]

theorem continuousTurn (up cmd : Bool) : Continuous (swing up cmd) := by
  unfold swing
  cases up <;> cases cmd <;> simp only [if_true, Bool.false_eq_true,
    Bool.true_eq_false, if_false] <;> fun_prop

theorem fitsTurn (up cmd : Bool) (t : Real) (ht : Set.Icc (0 : Real) 1 t) :
    Fits (swing up cmd t) := by
  have h := Real.sq_sqrt (show 0 <= 1-t^2 by nlinarith [ht.1, ht.2])
  cases up <;> cases cmd <;> constructor <;>
    norm_num [swing, HingePath.sq, A, B] <;> linarith

/-- The wrong sense ends exactly at the forbidden corner. -/
theorem finish (up cmd : Bool) :
    swing up cmd 1 = if cmd = up then flat else C := by
  cases up <;> cases cmd <;> norm_num [swing, flat, C]

def Clear (stop : Real) (up cmd : Bool) : Prop :=
  forall t : Real, Set.Icc 0 stop t -> Not (swing up cmd t = C)

theorem clearance (stop : Real) (up cmd : Bool) :
    Clear stop up cmd <-> Or (stop < 1) (cmd = up) := by
  constructor
  . intro h
    by_cases hlt : stop < 1
    . exact Or.inl hlt
    right
    by_contra ne
    apply h 1 (And.intro zero_le_one (le_of_not_gt hlt))
    rw [finish, if_neg ne]
  . intro good t ht hit
    have e := congrArg (fun p : Point => p.2.1) hit
    change (if cmd = up then -t else t) = (1 : Real) at e
    split at e
    . linarith [ht.1]
    . rename_i ne
      linarith [ht.2, good.resolve_right ne]

/-- A nontrivial movement, preserving the two moving bars and avoiding C. -/
def Permitted (stop : Real) (up cmd : Bool) : Prop :=
  And (0 < stop) (And (forall t : Real, Set.Icc 0 stop t -> Fits (swing up cmd t))
    (Clear stop up cmd))

def sees {K : Type} (report : Bool -> K) (up : Bool) (k : K) := k = report up

/-- A complete classification for deterministic preselected turns. -/
theorem information {K : Type} (report : Bool -> K) (stop : Real)
    (lo : 0 < stop) (hi : stop <= 1) :
    Works (sees report) (Permitted stop) <->
      Or (stop < 1) (Not (report true = report false)) := by
  constructor
  . intro works
    by_cases h : stop < 1
    . exact Or.inl h
    right
    intro same
    cases necessary works true with
    | intro a ok =>
      have link : Chain (sees report) true false :=
        Chain.overlap (report true) rfl same
      have ht := ((clearance stop true a).mp (ok true (.stay true)).2.2).resolve_left h
      have hf := ((clearance stop false a).mp (ok false link).2.2).resolve_left h
      cases ht.symm.trans hf
  . intro h
    classical
    let rule := fun k => if k = report true then true else false
    apply Exists.intro rule
    intro up
    refine Exists.intro (rule (report up)) (And.intro ?_ ?_)
    . refine And.intro lo (And.intro ?_ ?_)
      . intro t ht
        exact fitsTurn _ _ t (And.intro ht.1 (le_trans ht.2 hi))
      apply (clearance stop up _).mpr
      cases h with
      | inl lt => exact Or.inl lt
      | inr ne =>
        right
        cases up
        . exact if_neg (Ne.symm ne)
        . exact if_pos rfl
    . intro k seen
      exact congrArg rule seen

theorem blindQuarter :
    Not (Works (sees (fun b => readsAt (place b))) (Permitted 1)) := by
  intro h
  exact ((information _ 1 zero_lt_one le_rfl).mp h).resolve_left (lt_irrefl _) identical

theorem blindConstant : Not (Works (sees (fun _ : Bool => ())) (Permitted 1)) := by
  intro h
  exact ((information _ 1 zero_lt_one le_rfl).mp h).resolve_left (lt_irrefl _) rfl

def side (b : Bool) : Bool := decide (0 < (place b).2.2)

theorem oneBit : Works (sees side) (Permitted 1) := by
  apply (information side 1 zero_lt_one le_rfl).mpr
  right
  norm_num [side, place, top, bottom]

theorem short : Works (sees (fun _ => ())) (Permitted (1/2)) := by
  exact (information _ _ (by norm_num) (by norm_num)).mpr (Or.inl (by norm_num))

end
end Connections.HingeInformation
