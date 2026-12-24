import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Monotone.Basic

/-! A finite obstruction to strict preference by worst transformed loss.
The numerical rows are data. No solver or archive is assumed in the proof. -/
namespace Connections.TenScales

abbrev Menu := Fin 10
abbrev Axis := Fin 3

structure Entry where
  key : Nat
  value : Axis -> Nat

/-- Error in units of 10^(-30), scheduled work and size, in that order. -/
def row (key e w s : Nat) : Entry :=
  { key := key, value := fun a => if a = 0 then e else if a = 1 then w else s }

/-- The ten nominated settings in menu order. The default is unreachable. -/
def chosen (i : Menu) : Entry :=
  match i.val with
  | 0 => row 2 315397720702312600000000 27 23 -- R008
  | 1 => row 17 92363799703193720000000 54 59 -- R022
  | 2 => row 11 48657719923366890000000 16386 28 -- Q009
  | 3 => row 313 15122158623254706000000 70 74 -- R104
  | 4 => row 681 15927226769390080000000 7684 44 -- P060
  | 5 => row 12 3579958529647790000000 36866 31 -- Q111
  | 6 => row 570 655212185976692300000 32772 79 -- D126
  | 7 => row 569 2760897058083755400000 16388 79 -- D105
  | 8 => row 37 5005651530038689000000 14339 74 -- D035
  | 9 => row 24 4278345647640113000000 24579 64 -- D053
  | _ => row 0 0 0 0

/-- Entry in menu i when arguing against sharing with j. Diagonal unused. -/
def rival (i j : Menu) : Entry :=
  match i.val, j.val with
  | 0, 1 => row 3 100000000000000000 36 23
  | 0, 2 => row 3 100000000000000000 36 23
  | 0, 3 => row 3 100000000000000000 36 23
  | 0, 4 => row 3 100000000000000000 36 23
  | 0, 5 => row 3 100000000000000000 36 23
  | 0, 6 => row 3 100000000000000000 36 23
  | 0, 7 => row 3 100000000000000000 36 23
  | 0, 8 => row 3 100000000000000000 36 23
  | 0, 9 => row 3 100000000000000000 36 23
  | 1, 0 => row 1 125769440948774970000000 46 52
  | 1, 2 => row 2 100000000000000000 69 52
  | 1, 3 => row 2 100000000000000000 69 52
  | 1, 4 => row 2 100000000000000000 69 52
  | 1, 5 => row 2 100000000000000000 69 52
  | 1, 6 => row 2 100000000000000000 69 52
  | 1, 7 => row 2 100000000000000000 69 52
  | 1, 8 => row 2 100000000000000000 69 52
  | 1, 9 => row 2 100000000000000000 69 52
  | 2, 0 => row 10 194630897546373320000000 8194 28
  | 2, 1 => row 122 77416058996019620000000 12292 37
  | 2, 3 => row 177 23532375349368767000000 15365 72
  | 2, 4 => row 678 48450472517480610000000 836 39
  | 2, 5 => row 12 12164427210563245000000 32770 28
  | 2, 6 => row 12 12164427210563245000000 32770 28
  | 2, 7 => row 177 23532375349368767000000 15365 72
  | 2, 8 => row 177 23532375349368767000000 15365 72
  | 2, 9 => row 457 30711814280411780000000 7174 48
  | 3, 0 => row 1 125658100779229780000000 54 57
  | 3, 1 => row 41 65098560330714560000000 66 69
  | 3, 2 => row 2 100000000000000000 81 57
  | 3, 4 => row 2 100000000000000000 81 57
  | 3, 5 => row 2 100000000000000000 81 57
  | 3, 6 => row 2 100000000000000000 81 57
  | 3, 7 => row 2 100000000000000000 81 57
  | 3, 8 => row 2 100000000000000000 81 57
  | 3, 9 => row 2 100000000000000000 81 57
  | 4, 0 => row 121 155001229750629330000000 7172 42
  | 4, 1 => row 455 9703482875726650000000 2054 53
  | 4, 2 => row 122 38748139653658430000000 14340 42
  | 4, 3 => row 455 9703482875726650000000 2054 53
  | 4, 5 => row 123 9686897044399935000000 28676 42
  | 4, 6 => row 123 9686897044399935000000 28676 42
  | 4, 7 => row 455 9703482875726650000000 2054 53
  | 4, 8 => row 455 9703482875726650000000 2054 53
  | 4, 9 => row 455 9703482875726650000000 2054 53
  | 5, 0 => row 9 229118524681479500000000 4610 31
  | 5, 1 => row 10 57279422590795630000000 9218 31
  | 5, 2 => row 11 14319843009153873000000 18434 31
  | 5, 3 => row 11 14319843009153873000000 18434 31
  | 5, 4 => row 11 14319843009153873000000 18434 31
  | 5, 6 => row 24 1682504651515545800000 30723 74
  | 5, 7 => row 24 1682504651515545800000 30723 74
  | 5, 8 => row 24 1682504651515545800000 30723 74
  | 5, 9 => row 235 1589112776707452100000 32778 58
  | 6, 0 => row 8 295508133416359000000000 5122 57
  | 6, 1 => row 9 73884340185375030000000 10242 57
  | 6, 2 => row 10 18471977235780390000000 20482 57
  | 6, 3 => row 122 7578205783660433000000 28676 73
  | 6, 4 => row 122 7578205783660433000000 28676 73
  | 6, 5 => row 569 2706930216304034600000 16388 79
  | 6, 7 => row 569 2706930216304034600000 16388 79
  | 6, 8 => row 569 2706930216304034600000 16388 79
  | 6, 9 => row 569 2706930216304034600000 16388 79
  | 7, 0 => row 7 162772858335603680000000 2562 57
  | 7, 1 => row 8 40633676669280840000000 5122 57
  | 7, 2 => row 8 40633676669280840000000 5122 57
  | 7, 3 => row 9 10150986115788955000000 10242 57
  | 7, 4 => row 9 10150986115788955000000 10242 57
  | 7, 5 => row 10 2536817422378047000000 20482 57
  | 7, 6 => row 10 2536817422378047000000 20482 57
  | 7, 8 => row 65 3863823878456685000000 15364 78
  | 7, 9 => row 10 2536817422378047000000 20482 57
  | 8, 0 => row 7 219032744031414390000000 2306 55
  | 8, 1 => row 8 54725051050384976000000 4610 55
  | 8, 2 => row 9 13677155773285874000000 9218 55
  | 8, 3 => row 9 13677155773285874000000 9218 55
  | 8, 4 => row 9 13677155773285874000000 9218 55
  | 8, 5 => row 10 3418776541790904000000 18434 55
  | 8, 6 => row 10 3418776541790904000000 18434 55
  | 8, 7 => row 79 1673804515636846700000 15363 76
  | 8, 9 => row 10 3418776541790904000000 18434 55
  | 9, 0 => row 8 161764986207763840000000 4610 53
  | 9, 1 => row 9 40427760381947954000000 9218 53
  | 9, 2 => row 9 40427760381947954000000 9218 53
  | 9, 3 => row 10 10105252841314430000000 18434 53
  | 9, 4 => row 10 10105252841314430000000 18434 53
  | 9, 5 => row 11 2526105885314592800000 36866 53
  | 9, 6 => row 38 1882510520820920700000 28675 72
  | 9, 7 => row 79 2722488838461933300000 15363 74
  | 9, 8 => row 79 2722488838461933300000 15363 74
  | _, _ => chosen i

set_option maxHeartbeats 2000000 in
/-- Every ordered pair supplies a different key inside the closed box. -/
theorem boxes : forall i j : Menu, Ne i j ->
    Ne (rival i j).key (chosen i).key /\
    forall a, (rival i j).value a <= max ((chosen i).value a) ((chosen j).value a) := by
  decide

variable {S : Type} [LinearOrder S]
abbrev Scale (T : Type) := Axis -> Nat -> T

def score (f : Scale S) (x : Entry) : S :=
  max (f 0 (x.value 0)) (max (f 1 (x.value 1)) (f 2 (x.value 2)))

def Present (levels : Axis -> Set Nat) (x : Entry) :=
  forall a, levels a (x.value a)

theorem axisBound (f : Scale S) (x : Entry) (a : Axis) :
    f a (x.value a) <= score f x := by
  have cases : forall i : Axis, i = 0 \/ i = 1 \/ i = 2 := by decide
  rcases cases a with h | h | h <;> subst a
  . exact le_max_left _ _
  . exact le_trans (le_max_left _ _) (le_max_right _ _)
  . exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- A rival in the box cannot exceed the larger selected score. -/
theorem inBox {levels : Axis -> Set Nat} {f : Scale S}
    (inc : forall a, StrictMonoOn (f a) (levels a))
    {x y z : Entry} (hx : Present levels x) (hy : Present levels y)
    (hz : Present levels z)
    (inside : forall a, z.value a <= max (x.value a) (y.value a)) :
    score f z <= max (score f x) (score f y) := by
  have bound (a : Axis) : f a (z.value a) <= max (score f x) (score f y) := by
    rcases le_max_iff.mp (inside a) with h | h
    . exact le_trans ((inc a).monotoneOn (hz a) (hx a) h)
        (le_trans (axisBound f x a) (le_max_left _ _))
    . exact le_trans ((inc a).monotoneOn (hz a) (hy a) h)
        (le_trans (axisBound f y a) (le_max_right _ _))
  exact max_le (bound 0) (max_le (bound 1) (bound 2))

/-- The hypotheses use only the observed levels and the listed rivals. -/
theorem ten {levels : Axis -> Set Nat} {C : Type} [Fintype C]
    (color : Menu -> C) (f : C -> Scale S)
    (inc : forall c a, StrictMonoOn (f c a) (levels a))
    (hc : forall i, Present levels (chosen i))
    (hr : forall i j, Ne i j -> Present levels (rival i j))
    (win : forall i j, Ne i j -> Ne (rival i j).key (chosen i).key ->
      score (f (color i)) (chosen i) < score (f (color i)) (rival i j)) :
    10 <= Fintype.card C := by
  have inject : Function.Injective color := by
    intro i j same
    by_contra diff
    have step (a b : Menu) (h : Ne a b) :
        score (f (color a)) (chosen a) < score (f (color a)) (chosen b) := by
      have box := boxes a b h
      have lt := lt_of_lt_of_le (win a b h box.1)
        (inBox (inc (color a)) (hc a) (hc b) (hr a b h) box.2)
      exact (lt_max_iff.mp lt).resolve_left (lt_irrefl _)
    have x := step i j diff
    rw [same] at x
    exact (lt_asymm x) (step j i (Ne.symm diff))
  simpa [Menu] using Fintype.card_le_of_injective color inject

end Connections.TenScales
