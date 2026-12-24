import Mathlib.Order.Monotone.Basic

/-! Two binary choices under a single maximum of three increasing scales. -/
namespace Connections.CommonScale

structure Card (E W N : Type) where
  err : E
  work : W
  size : N

variable {E W N S : Type} [LinearOrder W] [LinearOrder N] [LinearOrder S]

/-- The same three functions are used for every alternative in both comparisons. -/
def score (e : E -> S) (w : W -> S) (s : N -> S) (x : Card E W N) :=
  max (e x.err) (max (w x.work) (s x.size))

/-- If A ties or beats B despite both costs, B's error covers A's entire score. -/
theorem cover {e : E -> S} {w : W -> S} {s : N -> S}
    (hw : StrictMono w) (hs : StrictMono s) {a b : Card E W N}
    (work : b.work < a.work) (size : b.size < a.size)
    (first : score e w s a <= score e w s b) : score e w s a <= e b.err := by
  by_contra no
  have small : max (w b.work) (s b.size) < score e w s a :=
    max_lt (lt_of_lt_of_le (hw work) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (lt_of_lt_of_le (hs size) (le_trans (le_max_right _ _) (le_max_right _ _)))
  exact (not_lt_of_ge first) (max_lt (lt_of_not_ge no) small)

variable [LinearOrder E]

/-- Weak preference for A forces strict preference for D over C.
B and C may even have equal errors. -/
theorem obstruction {e : E -> S} {w : W -> S} {s : N -> S}
    (he : StrictMono e) (hw : StrictMono w) (hs : StrictMono s)
    {a b c d : Card E W N}
    (bw : b.work < a.work) (bs : b.size < a.size)
    (bc : b.err <= c.err) (dc : d.err < c.err)
    (dw : d.work < a.work) (ds : d.size < a.size)
    (first : score e w s a <= score e w s b) :
    score e w s d < score e w s c := by
  have cap := le_trans (cover hw hs bw bs first) (he.monotone bc)
  have costs : max (w a.work) (s a.size) <= e c.err := le_trans (le_max_right _ _) cap
  have cheap : max (w d.work) (s d.size) < e c.err :=
    max_lt (lt_of_lt_of_le (hw dw) (le_trans (le_max_left _ _) costs))
      (lt_of_lt_of_le (hs ds) (le_trans (le_max_right _ _) costs))
  exact lt_of_lt_of_le (max_lt (he dc) cheap) (le_max_left _ _)

abbrev Row := Card Nat Nat Nat

/-- Converse for two isolated comparisons of integer levels with strict
within-pair tradeoffs and D cheaper than A on both resources. -/
theorem possibleIff (a b c d : Row)
    (ab : a.err < b.err) (bw : b.work < a.work) (bs : b.size < a.size)
    (dc : d.err < c.err) (cw : c.work < d.work) (cs : c.size < d.size)
    (dw : d.work < a.work) (ds : d.size < a.size) :
    (exists e w s : Nat -> Nat, StrictMono e /\ StrictMono w /\ StrictMono s /\
      score e w s a <= score e w s b /\ score e w s c <= score e w s d) <->
      c.err < b.err := by
  constructor
  . intro h
    have p := h.choose_spec.choose_spec.choose_spec
    exact lt_of_not_ge (fun bc => (not_lt_of_ge p.2.2.2.2)
      (obstruction p.1 p.2.1 p.2.2.1 bw bs bc dc dw ds p.2.2.2.1))
  . intro cb
    let jump := a.work + a.size + c.err + 2
    let e := fun i : Nat => if i < b.err then i else i + jump
    let shift := fun i : Nat => i + c.err + 1
    have inc : StrictMono e := by
      intro i j ij
      unfold e
      split <;> split <;> omega
    have up : StrictMono shift := by
      intro i j ij
      unfold shift
      omega
    refine Exists.intro e (Exists.intro shift (Exists.intro shift
      (And.intro inc (And.intro up (And.intro up (And.intro ?_ ?_))))))
    . simp only [score,e,shift,if_pos ab,if_neg (lt_irrefl b.err),jump]
      omega
    . simp only [score,e,shift,if_pos cb,if_pos (lt_trans dc cb)]
      omega

/-- Integer error units are 1e-29 of relative error. -/
def a23 : Row := Card.mk 88160384752158890000 10243 58
def b9 : Row := Card.mk 151015770667094130000 7170 47
def c2 : Row := Card.mk 31539772070231260000000 27 23
def d58 : Row := Card.mk 14172009044478669 30 24

/-- Even co-winning both comparisons is impossible. -/
theorem fourRows (e w s : Nat -> S) (he : StrictMono e) (hw : StrictMono w)
    (hs : StrictMono s) (first : score e w s a23 <= score e w s b9) :
    score e w s d58 < score e w s c2 :=
  obstruction he hw hs (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) first

end Connections.CommonScale
