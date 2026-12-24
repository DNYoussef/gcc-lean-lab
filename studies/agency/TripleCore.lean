import Carse.Core

/-! A common split for three players. The information set can be infinite.
Every number, including the guaranteed floor, uses the same units.
This is an elementary two-dimensional Helly argument written in the
coordinates of Carse.Core. The maximum need not be attained. -/
set_option autoImplicit false
namespace Carse.Study.Triples
open Carse.Core Carse.Cooperation Carse.Alignment.RatchetAndCore

variable {W I R : Type}

noncomputable def cap (f : W -> Real) : Real := sSup (Set.range f)

private theorem upper {f : W -> Real} {b : Real} (h : forall w, f w <= b) (w : W) :
    f w <= cap f := by
  apply le_csSup _ (Set.mem_range_self w)
  exact Exists.intro b (by intro y hy; cases hy; rename_i x hx; rw [<- hx]; exact h x)

section
variable [Nonempty W]

private theorem least {f : W -> Real} {b : Real} (h : forall w, f w <= b) :
    cap f <= b := by
  exact csSup_le (Set.range_nonempty f) (by intro y hy; cases hy; rename_i x hx; rw [<- hx]; exact h x)

private theorem two {a b : W -> Real} {u : Real}
    (h : forall i j, a i + b j <= u) : cap a + cap b <= u := by
  apply le_sub_iff_add_le.mp
  apply least
  intro i
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  exact le_sub_iff_add_le.mp (least (fun j => by linarith [h i j]))

private theorem three {a b c : W -> Real} {u : Real}
    (h : forall i j k, a i + b j + c k <= u) : cap a + cap b + cap c <= u := by
  apply le_sub_iff_add_le.mp
  apply two
  intro i j
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  exact le_sub_iff_add_le.mp (least (fun k => by linarith [h i j k]))

def Mixed (V f : Real) (u v w : Claims) : Prop :=
    u.ab + v.bc + w.ac <= 2*V /\
    u.a + v.bc <= V /\ u.b + v.ac <= V /\
    max u.c f + v.ab <= V /\
    u.a + v.b + max w.c f <= V

private theorem mix {V f : Real} {u v w : Claims} {p : Split}
    (hi : Safe V f u p) (hj : Safe V f v p) (hk : Safe V f w p) :
    Mixed V f u v w := by
  unfold Safe InCore3 at hi hj hk
  have li := max_le hi.1.2.2.2.1 hi.2
  have lk := max_le hk.1.2.2.2.1 hk.2
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))) <;> linarith

/-- Each of the five tests can mix claims from different worlds. -/
def Cross (V f : Real) (v : W -> Claims) : Prop :=
  forall i j k, Mixed V f (v i) (v j) (v k)

/-- A single allocation for every world exists exactly under the mixed tests. -/
theorem common_iff (V f : Real) (v : W -> Claims) :
    (Exists fun p => forall w, Safe V f (v w) p) <-> Cross V f v := by
  have o := Classical.choice (inferInstance : Nonempty W)
  constructor
  . intro h
    cases h
    rename_i p ok
    intro i j k
    exact mix (ok i) (ok j) (ok k)
  intro h
  let a := fun i => (v i).a
  let b := fun i => (v i).b
  let c := fun i => max (v i).c f
  let ab := fun i => (v i).ab
  let bc := fun i => (v i).bc
  let ac := fun i => (v i).ac
  let m := Claims.mk (cap a) (cap b) (cap c) (cap ab) (cap bc) (cap ac)
  have ha : forall i, a i <= cap a :=
    upper (b := V - bc o) (fun i => le_sub_iff_add_le.mpr (h i o o).2.1)
  have hb : forall i, b i <= cap b :=
    upper (b := V - ac o) (fun i => le_sub_iff_add_le.mpr (h i o o).2.2.1)
  have hc : forall i, c i <= cap c :=
    upper (b := V - ab o) (fun i => le_sub_iff_add_le.mpr (h i o o).2.2.2.1)
  have hab : forall i, ab i <= cap ab :=
    upper (b := V - c o) (fun i => le_sub_iff_add_le'.mpr (h o i o).2.2.2.1)
  have hbc : forall i, bc i <= cap bc :=
    upper (b := V - a o) (fun i => le_sub_iff_add_le'.mpr (h o i o).2.1)
  have hac : forall i, ac i <= cap ac :=
    upper (b := V - b o) (fun i => le_sub_iff_add_le'.mpr (h o i o).2.2.1)
  have test : Five V f m := by
    dsimp only [Five,m]
    rw [max_eq_left (le_trans (le_max_right _ _) (hc o))]
    exact And.intro (three (fun i j k => (h i j k).1))
      (And.intro (two (fun i j => (h i j o).2.1))
      (And.intro (two (fun i j => (h i j o).2.2.1))
      (And.intro (two (fun i j => (h i j o).2.2.2.1))
        (three (fun i j k => (h i j k).2.2.2.2)))))
  obtain step := (feasible V f m).mpr test
  cases step
  rename_i p ok
  refine Exists.intro p (fun i => And.intro ?_ ok.2)
  have core := ok.1
  exact And.intro core.1 (And.intro ((ha i).trans core.2.1)
    (And.intro ((hb i).trans core.2.2.1)
    (And.intro ((le_trans (le_max_left _ _) (hc i)).trans core.2.2.2.1)
    (And.intro ((hab i).trans core.2.2.2.2.1)
      (And.intro ((hbc i).trans core.2.2.2.2.2.1) ((hac i).trans core.2.2.2.2.2.2))))))

end

def Agree (obs : I -> W -> R) (V f : Real) (v : W -> Claims) : Prop :=
  Exists fun a => Implementable obs a /\ forall w, Safe V f (v w) (a w)

def Together (V f : Real) (u v w : Claims) : Prop :=
  Exists fun p => Safe V f u p /\ Safe V f v p /\ Safe V f w p

/-- Repetitions are allowed. The links are paths through the original model.
A path between two of the three worlds may use additional worlds. -/
theorem agreement_three (obs : I -> W -> R) (V f : Real) (v : W -> Claims) :
    Agree obs V f v <->
      forall i j k, Linked obs i j -> Linked obs i k ->
        Together V f (v i) (v j) (v k) := by
  constructor
  . intro ok i j k ij ik
    cases ok
    rename_i a h
    refine Exists.intro (a i) (And.intro (h.2 i) (And.intro ?_ ?_))
    . rw [constantOnLinks obs h.1 ij]
      exact h.2 j
    rw [constantOnLinks obs h.1 ik]
    exact h.2 k
  intro triples
  letI : Nonempty Split := Nonempty.intro (Split.mk 0 0 0)
  apply (agreementIff obs (fun i => Safe V f (v i))).mpr
  intro x
  let S := {y : W // Linked obs x y}
  letI : Nonempty S := Nonempty.intro (Subtype.mk x (.refl x))
  let c : S -> Claims := fun i => v i.val
  have h : Cross V f c := by
    intro i j k
    have test := triples i.val j.val k.val
      (.chain (.rev i.property) j.property) (.chain (.rev i.property) k.property)
    cases test
    rename_i p ok
    exact mix ok.1 ok.2.1 ok.2.2
  have shared := (common_iff V f c).mpr h
  cases shared
  rename_i p all
  exact Exists.intro p (fun y hy => all (Subtype.mk y hy))

inductive State where
  | early | middle | late
  deriving DecidableEq

open State

def claims : State -> Claims
  | early => Claims.mk 0 0 0 0.70 0 0
  | middle => Claims.mk 0 0 0 0 0.70 0
  | late => Claims.mk 0 0 0 0 0 0.70

def signal (i : Bool) (s : State) : Bool :=
  if i then decide (s = early) else decide (s = late)

theorem pairwise (i j : State) :
    Exists fun p => Safe 1 0.25 (claims i) p /\ Safe 1 0.25 (claims j) p := by
  rw [common]
  cases i <;> cases j <;> norm_num [Five,claims,envelope,max_def]

theorem distinct_records : Function.Injective (fun s => fun i => signal i s) := by
  intro i j h
  have a := congrFun h true
  have b := congrFun h false
  cases i <;> cases j <;> simp_all [signal]

theorem no_agreement : Not (Agree signal 1 0.25 claims) := by
  intro ok
  have left : Linked signal middle early := .same false (by decide)
  have right : Linked signal middle late := .same true (by decide)
  have bad := (agreement_three signal 1 0.25 claims).mp ok middle early late left right
  cases bad
  rename_i p h
  norm_num [Safe,claims,InCore3] at h
  linarith

/-- Publish one of the two existing observations to everyone. Two worlds
stay indistinguishable. Both use exactly the same split. -/
theorem one_bit : Agree (fun i s => (signal i s,signal true s)) 1 0.25 claims := by
  let split := fun a : Bool =>
    if a then Split.mk 0.35 0.35 0.30 else Split.mk 0.30 0.30 0.40
  refine Exists.intro (fun s => split (signal true s)) (And.intro ?_ ?_)
  . exact fun _ => Exists.intro (fun x => split x.2) (fun _ => rfl)
  intro w
  cases w <;> simp [signal] <;> norm_num [split,claims,Safe,InCore3]

end Carse.Study.Triples
