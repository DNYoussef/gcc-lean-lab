import Mathlib.Order.Basic

/-! Three weak choices that cannot be explained by two Pareto rankings. -/
set_option autoImplicit false
namespace Connections.ThreeRankings

/-- Recorded losses. Relative errors are clamped below at 1e-13 and written exactly in units of 1e-26. -/
structure Row where
  err : Nat
  work : Nat
  size : Nat

def Better (x y : Row) : Prop :=
  x.err <= y.err /\ x.work <= y.work /\ x.size <= y.size /\
  (x.err < y.err \/ x.work < y.work \/ x.size < y.size)

variable {S T : Type} [LinearOrder S] [LinearOrder T]

/-- Lower scores win. There is no restriction to linear or separable scores. -/
def Preserves (f : Row -> S) : Prop :=
  forall x y, Better x y -> f x < f y

/-- A and C cannot both win, even weakly, against B and D respectively
if each rival improves on the other menu's choice. -/
theorem clash {f : Row -> S} (h : Preserves f) {a b c d : Row}
    (bc : Better b c) (da : Better d a)
    (ab : f a <= f b) (cd : f c <= f d) : False :=
  (not_lt_of_ge cd) (lt_trans (h d a da) (lt_of_le_of_lt ab (h b c bc)))

-- The subscript is the integer key within the named menu.
def d022_162 : Row := Row.mk 262703108867059000 8197 83
def d022_11 : Row := Row.mk 46529278241063993 36866 55
def d022_121 : Row := Row.mk 67511518962720930 13316 71
def d047_25 : Row := Row.mk 6818600646879782000 49155 64
def d047_70 : Row := Row.mk 10000000000000 33 74
def y018_681 : Row := Row.mk 187373764301003900 14340 75
def y018_162 : Row := Row.mk 79639715864516760 8197 83
def y018_11 : Row := Row.mk 61021479380097450 36866 55

/-- Two directed comparisons for each of the three pairs of menus. -/
theorem comparisons :
    (Better d022_11 d047_25 /\ Better d047_70 d022_162) /\
    (Better d022_121 y018_681 /\ Better y018_162 d022_162) /\
    (Better d047_70 y018_681 /\ Better y018_11 d047_25) := by
  unfold Better
  decide

-- These are necessary comparisons with specific rivals, not full menus.
def fitsD022 (f : Row -> S) : Prop :=
  f d022_162 <= f d022_11 /\ f d022_162 <= f d022_121

def fitsD047 (f : Row -> S) : Prop :=
  f d047_25 <= f d047_70

def fitsY018 (f : Row -> S) : Prop :=
  f y018_681 <= f y018_162 /\ f y018_681 <= f y018_11

/-- Each individual ranking can account for at most one of the choices. -/
theorem separate {f : Row -> S} (h : Preserves f) :
    (fitsD022 f -> Not (fitsD047 f)) /\
    (fitsD022 f -> Not (fitsY018 f)) /\
    (fitsD047 f -> Not (fitsY018 f)) := by
  have ab := comparisons.1
  have ac := comparisons.2.1
  have bc := comparisons.2.2
  exact And.intro (fun a b => clash h ab.1 ab.2 a.1 b)
    (And.intro (fun a c => clash h ac.1 ac.2 a.2 c.1)
      (fun b c => clash h bc.1 bc.2 b c.2))

/-- Each menu may use either ranking, but must use the same one for
all its own comparisons. The two codomains can even be different. -/
theorem noTwo {f : Row -> S} {g : Row -> T} (hf : Preserves f) (hg : Preserves g)
    (a : fitsD022 f \/ fitsD022 g)
    (b : fitsD047 f \/ fitsD047 g)
    (c : fitsY018 f \/ fitsY018 g) : False := by
  have p := separate hf
  have q := separate hg
  cases a with
  | inl af =>
    have bg := b.resolve_left (p.1 af)
    exact q.2.2 bg (c.resolve_left (p.2.1 af))
  | inr ag =>
    have bf := b.resolve_right (q.1 ag)
    exact p.2.2 bf (c.resolve_right (q.2.1 ag))

end Connections.ThreeRankings
