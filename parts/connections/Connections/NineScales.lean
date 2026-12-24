import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Monotone.Basic

/-! Eighteen finite menus require at least nine common maximum-loss rules.
The graph argument and the numerical exclusions are separate. -/
namespace Connections.NineScales

inductive Menu
  | R022
  | R104
  | R008
  | Q132
  | D106
  | D035
  | D136
  | Q001
  | Q044
  | Q009
  | R061
  | I004
  | P103
  | R026
  | R160
  | D008
  | D124
  | P073

abbrev Color := Fin 8

/-- These 93 pairs may not share a color. -/
structure Pairs (c : Menu -> Color) : Prop where
  pD008_D124 : Not (c .D008 = c .D124)
  pD008_P073 : Not (c .D008 = c .P073)
  pD008_P103 : Not (c .D008 = c .P103)
  pD008_Q001 : Not (c .D008 = c .Q001)
  pD008_R008 : Not (c .D008 = c .R008)
  pD008_R026 : Not (c .D008 = c .R026)
  pD008_R061 : Not (c .D008 = c .R061)
  pD008_R160 : Not (c .D008 = c .R160)
  pD035_D136 : Not (c .D035 = c .D136)
  pD035_Q001 : Not (c .D035 = c .Q001)
  pD035_D106 : Not (c .D035 = c .D106)
  pD106_D136 : Not (c .D106 = c .D136)
  pD106_Q001 : Not (c .D106 = c .Q001)
  pD124_P073 : Not (c .D124 = c .P073)
  pD124_P103 : Not (c .D124 = c .P103)
  pD124_Q001 : Not (c .D124 = c .Q001)
  pD124_R008 : Not (c .D124 = c .R008)
  pD124_R026 : Not (c .D124 = c .R026)
  pD124_R061 : Not (c .D124 = c .R061)
  pD124_R160 : Not (c .D124 = c .R160)
  pD136_Q001 : Not (c .D136 = c .Q001)
  pD035_I004 : Not (c .D035 = c .I004)
  pD106_I004 : Not (c .D106 = c .I004)
  pD136_I004 : Not (c .D136 = c .I004)
  pI004_Q001 : Not (c .I004 = c .Q001)
  pI004_R022 : Not (c .I004 = c .R022)
  pI004_R061 : Not (c .I004 = c .R061)
  pI004_R104 : Not (c .I004 = c .R104)
  pP073_P103 : Not (c .P073 = c .P103)
  pP073_Q001 : Not (c .P073 = c .Q001)
  pP073_R008 : Not (c .P073 = c .R008)
  pP073_R026 : Not (c .P073 = c .R026)
  pP073_R061 : Not (c .P073 = c .R061)
  pP073_R160 : Not (c .P073 = c .R160)
  pP103_Q001 : Not (c .P103 = c .Q001)
  pP103_R022 : Not (c .P103 = c .R022)
  pP103_R061 : Not (c .P103 = c .R061)
  pP103_R104 : Not (c .P103 = c .R104)
  pD035_Q009 : Not (c .D035 = c .Q009)
  pD106_Q009 : Not (c .D106 = c .Q009)
  pD136_Q009 : Not (c .D136 = c .Q009)
  pQ001_Q009 : Not (c .Q001 = c .Q009)
  pQ009_Q044 : Not (c .Q009 = c .Q044)
  pQ009_R022 : Not (c .Q009 = c .R022)
  pQ009_R104 : Not (c .Q009 = c .R104)
  pD035_Q044 : Not (c .D035 = c .Q044)
  pD106_Q044 : Not (c .D106 = c .Q044)
  pD136_Q044 : Not (c .D136 = c .Q044)
  pQ001_Q044 : Not (c .Q001 = c .Q044)
  pQ044_R008 : Not (c .Q044 = c .R008)
  pQ044_R022 : Not (c .Q044 = c .R022)
  pQ044_R104 : Not (c .Q044 = c .R104)
  pD035_Q132 : Not (c .D035 = c .Q132)
  pD106_Q132 : Not (c .D106 = c .Q132)
  pD136_Q132 : Not (c .D136 = c .Q132)
  pQ001_Q132 : Not (c .Q001 = c .Q132)
  pD035_R008 : Not (c .D035 = c .R008)
  pD106_R008 : Not (c .D106 = c .R008)
  pD136_R008 : Not (c .D136 = c .R008)
  pQ001_R008 : Not (c .Q001 = c .R008)
  pQ132_R008 : Not (c .Q132 = c .R008)
  pD035_R022 : Not (c .D035 = c .R022)
  pD106_R022 : Not (c .D106 = c .R022)
  pD136_R022 : Not (c .D136 = c .R022)
  pQ001_R022 : Not (c .Q001 = c .R022)
  pQ132_R022 : Not (c .Q132 = c .R022)
  pR008_R022 : Not (c .R008 = c .R022)
  pR022_R104 : Not (c .R022 = c .R104)
  pD035_R026 : Not (c .D035 = c .R026)
  pD106_R026 : Not (c .D106 = c .R026)
  pD136_R026 : Not (c .D136 = c .R026)
  pQ001_R026 : Not (c .Q001 = c .R026)
  pR008_R026 : Not (c .R008 = c .R026)
  pD035_R061 : Not (c .D035 = c .R061)
  pD106_R061 : Not (c .D106 = c .R061)
  pD136_R061 : Not (c .D136 = c .R061)
  pQ001_R061 : Not (c .Q001 = c .R061)
  pQ009_R061 : Not (c .Q009 = c .R061)
  pR022_R061 : Not (c .R022 = c .R061)
  pR061_R104 : Not (c .R061 = c .R104)
  pD035_R104 : Not (c .D035 = c .R104)
  pD106_R104 : Not (c .D106 = c .R104)
  pD136_R104 : Not (c .D136 = c .R104)
  pQ001_R104 : Not (c .Q001 = c .R104)
  pQ132_R104 : Not (c .Q132 = c .R104)
  pR008_R104 : Not (c .R008 = c .R104)
  pD035_R160 : Not (c .D035 = c .R160)
  pD106_R160 : Not (c .D106 = c .R160)
  pD136_R160 : Not (c .D136 = c .R160)
  pI004_R160 : Not (c .I004 = c .R160)
  pQ001_R160 : Not (c .Q001 = c .R160)
  pQ132_R160 : Not (c .Q132 = c .R160)
  pR026_R160 : Not (c .R026 = c .R160)

/-- Each of these triples must use at least two colors. -/
structure Triples (c : Menu -> Color) : Prop where
  first : Not (c .I004 = c .P103 /\ c .I004 = c .R008)
  second : Not (c .Q044 = c .R026 /\ c .Q044 = c .R061)

/-- Eight colors satisfying the 93 listed pair constraints. -/
def weak : Menu -> Color
  | .R022 => 0
  | .R104 => 1
  | .R008 => 2
  | .Q132 => 3
  | .D106 => 4
  | .D035 => 5
  | .D136 => 6
  | .Q001 => 7
  | .Q044 => 3
  | .Q009 => 2
  | .R061 => 3
  | .I004 => 2
  | .P103 => 2
  | .R026 => 0
  | .R160 => 1
  | .D008 => 4
  | .D124 => 5
  | .P073 => 6

theorem pairModel : Pairs weak := by
  constructor <;> decide

theorem modelBreaks : Not (Triples weak) := by
  intro both
  exact both.first (by decide)

/-- The independent finite coloring contradiction. -/
theorem noEight (c : Menu -> Color) (g : Pairs c) (t : Triples c) : False := by
  let palette := [c .R022,c .R104,c .R008,c .Q132,c .D106,c .D035,c .D136,c .Q001]
  have distinct : palette.Nodup := by
    simp [palette,
      g.pR022_R104,
      (Ne.symm g.pR008_R022),
      (Ne.symm g.pQ132_R022),
      (Ne.symm g.pD106_R022),
      (Ne.symm g.pD035_R022),
      (Ne.symm g.pD136_R022),
      (Ne.symm g.pQ001_R022),
      (Ne.symm g.pR008_R104),
      (Ne.symm g.pQ132_R104),
      (Ne.symm g.pD106_R104),
      (Ne.symm g.pD035_R104),
      (Ne.symm g.pD136_R104),
      (Ne.symm g.pQ001_R104),
      (Ne.symm g.pQ132_R008),
      (Ne.symm g.pD106_R008),
      (Ne.symm g.pD035_R008),
      (Ne.symm g.pD136_R008),
      (Ne.symm g.pQ001_R008),
      (Ne.symm g.pD106_Q132),
      (Ne.symm g.pD035_Q132),
      (Ne.symm g.pD136_Q132),
      (Ne.symm g.pQ001_Q132),
      (Ne.symm g.pD035_D106),
      g.pD106_D136,
      g.pD106_Q001,
      g.pD035_D136,
      g.pD035_Q001,
      g.pD136_Q001]
  have cover (x : Menu) : c x = c .R022 \/
      c x = c .R104 \/
      c x = c .R008 \/
      c x = c .Q132 \/
      c x = c .D106 \/
      c x = c .D035 \/
      c x = c .D136 \/
      c x = c .Q001 := by
    have mem : Membership.mem palette (c x) := by
      by_contra miss
      have nine := (List.nodup_cons.mpr (And.intro miss distinct)).length_le_card
      change 9 <= Fintype.card (Fin 8) at nine
      rw [Fintype.card_fin] at nine
      exact (by decide : Not (9 <= 8)) nine
    simpa [palette] using mem
  have aQ044 : c .Q044 = c .Q132 := by
    simpa only [g.pQ044_R022,
      g.pQ044_R104,
      g.pQ044_R008,
      (Ne.symm g.pD106_Q044),
      (Ne.symm g.pD035_Q044),
      (Ne.symm g.pD136_Q044),
      (Ne.symm g.pQ001_Q044), false_or, or_false] using cover .Q044
  have aQ009 : c .Q009 = c .R008 \/
      c .Q009 = c .Q132 := by
    simpa only [g.pQ009_R022,
      g.pQ009_R104,
      (Ne.symm g.pD106_Q009),
      (Ne.symm g.pD035_Q009),
      (Ne.symm g.pD136_Q009),
      (Ne.symm g.pQ001_Q009), false_or, or_false] using cover .Q009
  have aR061 : c .R061 = c .R008 \/
      c .R061 = c .Q132 := by
    simpa only [(Ne.symm g.pR022_R061),
      g.pR061_R104,
      (Ne.symm g.pD106_R061),
      (Ne.symm g.pD035_R061),
      (Ne.symm g.pD136_R061),
      (Ne.symm g.pQ001_R061), false_or, or_false] using cover .R061
  have aI004 : c .I004 = c .R008 \/
      c .I004 = c .Q132 := by
    simpa only [g.pI004_R022,
      g.pI004_R104,
      (Ne.symm g.pD106_I004),
      (Ne.symm g.pD035_I004),
      (Ne.symm g.pD136_I004),
      g.pI004_Q001, false_or, or_false] using cover .I004
  have aP103 : c .P103 = c .R008 \/
      c .P103 = c .Q132 \/
      c .P103 = c .D106 \/
      c .P103 = c .D035 \/
      c .P103 = c .D136 := by
    simpa only [g.pP103_R022,
      g.pP103_R104,
      g.pP103_Q001, false_or, or_false] using cover .P103
  have aR026 : c .R026 = c .R022 \/
      c .R026 = c .R104 \/
      c .R026 = c .Q132 := by
    simpa only [(Ne.symm g.pR008_R026),
      (Ne.symm g.pD106_R026),
      (Ne.symm g.pD035_R026),
      (Ne.symm g.pD136_R026),
      (Ne.symm g.pQ001_R026), false_or, or_false] using cover .R026
  have aR160 : c .R160 = c .R022 \/
      c .R160 = c .R104 \/
      c .R160 = c .R008 := by
    simpa only [(Ne.symm g.pQ132_R160),
      (Ne.symm g.pD106_R160),
      (Ne.symm g.pD035_R160),
      (Ne.symm g.pD136_R160),
      (Ne.symm g.pQ001_R160), false_or, or_false] using cover .R160
  have aD008 : c .D008 = c .R022 \/
      c .D008 = c .R104 \/
      c .D008 = c .Q132 \/
      c .D008 = c .D106 \/
      c .D008 = c .D035 \/
      c .D008 = c .D136 := by
    simpa only [g.pD008_R008,
      g.pD008_Q001, false_or, or_false] using cover .D008
  have aD124 : c .D124 = c .R022 \/
      c .D124 = c .R104 \/
      c .D124 = c .Q132 \/
      c .D124 = c .D106 \/
      c .D124 = c .D035 \/
      c .D124 = c .D136 := by
    simpa only [g.pD124_R008,
      g.pD124_Q001, false_or, or_false] using cover .D124
  have aP073 : c .P073 = c .R022 \/
      c .P073 = c .R104 \/
      c .P073 = c .Q132 \/
      c .P073 = c .D106 \/
      c .P073 = c .D035 \/
      c .P073 = c .D136 := by
    simpa only [g.pP073_R008,
      g.pP073_Q001, false_or, or_false] using cover .P073

  have first := t.first
  have second := t.second
  have z1 := g.pQ009_Q044
  have z2 := g.pQ009_R061
  have z3 := g.pI004_R061
  have z4 := g.pI004_R160
  have z5 := g.pP103_R061
  have z6 := g.pR026_R160
  have y1 : c .Q009 = c .R008 := by grind only
  have y2 : c .R061 = c .Q132 := by grind only
  have y3 : c .I004 = c .R008 := by grind only
  have y4 : c .R026 = c .R022 \/
      c .R026 = c .R104 := by grind only
  have y5 : c .R160 = c .R022 \/
      c .R160 = c .R104 := by grind only
  have y6 : c .P103 = c .D106 \/
      c .P103 = c .D035 \/
      c .P103 = c .D136 := by grind only
  have zD008R026 := g.pD008_R026
  have zD008R160 := g.pD008_R160
  have zD008R061 := g.pD008_R061
  have zD008P103 := g.pD008_P103
  have bD008 : c .D008 = c .D106 \/
      c .D008 = c .D035 \/
      c .D008 = c .D136 := by grind only
  have zD124R026 := g.pD124_R026
  have zD124R160 := g.pD124_R160
  have zD124R061 := g.pD124_R061
  have zD124P103 := g.pD124_P103
  have bD124 : c .D124 = c .D106 \/
      c .D124 = c .D035 \/
      c .D124 = c .D136 := by grind only
  have zP073R026 := g.pP073_R026
  have zP073R160 := g.pP073_R160
  have zP073R061 := g.pP073_R061
  have zP073P103 := g.pP073_P103
  have bP073 : c .P073 = c .D106 \/
      c .P073 = c .D035 \/
      c .P073 = c .D136 := by grind only

  have final1 := g.pD008_D124
  have final2 := g.pD008_P073
  have final3 := g.pD124_P073
  grind only

abbrev Axis := Fin 3
abbrev Row := Axis -> Nat

def row (e w n : Nat) : Row := fun i =>
  if i = 0 then e else if i = 1 then w else n

variable {S : Type} [LinearOrder S]
abbrev Scale (T : Type) := Axis -> Nat -> T

def loss (f : Scale S) (x : Row) :=
  max (f 0 (x 0)) (max (f 1 (x 1)) (f 2 (x 2)))

/-- Only values inside the designated axis domains require monotonicity.
The row comparisons themselves require membership in these domains. -/
def Allows (levels : Axis -> Set Nat) (f : Scale S) (x y : Row) : Prop :=
  (forall i, levels i (x i)) /\ (forall i, levels i (y i)) /\ loss f x <= loss f y

variable {levels : Axis -> Set Nat}

theorem transfer {f : Color -> Scale S} {u v : Color} {x y : Row}
    (h : Allows levels (f u) x y) (same : u = v) : Allows levels (f v) x y := by rw [<- same]; exact h

theorem bound (f : Scale S) (x : Row) (i : Axis) : f i (x i) <= loss f x := by
  have cases : forall j : Axis, j = 0 \/ j = 1 \/ j = 2 := by decide
  rcases cases i with eq | eq | eq <;> subst i
  . exact le_max_left _ _
  . exact le_trans (le_max_left _ _) (le_max_right _ _)
  . exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem under (f : Scale S) (x : Row) (i j k : Axis) (m : S)
    (cover : forall l : Axis, l = i \/ l = j \/ l = k)
    (a : f i (x i) < m) (b : f j (x j) < m) (c : f k (x k) < m) :
    loss f x < m := by
  have every (l : Axis) : f l (x l) < m := by
    rcases cover l with eq | eq | eq <;> subst l <;> assumption
  exact max_lt (every 0) (max_lt (every 1) (every 2))

/-- Ordered elimination of the three top values. Equalities are
allowed only on axes already shown strictly below the maximum. -/
theorem block {f : Scale S} (inc : forall i, StrictMonoOn (f i) (levels i))
    (i j k : Axis) (cover : forall l : Axis, l = i \/ l = j \/ l = k)
    {a b c x y z : Row}
    (h1 : Allows levels f a x) (h2 : Allows levels f b y) (h3 : Allows levels f c z)
    (a1 : x i < a i) (a2 : x j < b j) (a3 : x k < c k)
    (b1 : y i <= a i) (b2 : y j < b j) (b3 : y k < c k)
    (c1 : z i <= a i) (c2 : z j <= b j) (c3 : z k < c k) : False := by
  let m := max (f i (a i)) (max (f j (b j)) (f k (c k)))
  have hi : f i (a i) <= m := le_max_left _ _
  have hj : f j (b j) <= m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk : f k (c k) <= m := le_trans (le_max_right _ _) (le_max_right _ _)
  have first : f i (a i) < m :=
    lt_of_le_of_lt (le_trans (bound f a i) h1.2.2) (under f x i j k m cover
      (lt_of_lt_of_le (inc i (h1.2.1 i) (h1.1 i) a1) hi)
      (lt_of_lt_of_le (inc j (h1.2.1 j) (h2.1 j) a2) hj)
      (lt_of_lt_of_le (inc k (h1.2.1 k) (h3.1 k) a3) hk))
  have second : f j (b j) < m :=
    lt_of_le_of_lt (le_trans (bound f b j) h2.2.2) (under f y i j k m cover
      (lt_of_le_of_lt ((inc i).monotoneOn (h2.2.1 i) (h1.1 i) b1) first)
      (lt_of_lt_of_le (inc j (h2.2.1 j) (h2.1 j) b2) hj)
      (lt_of_lt_of_le (inc k (h2.2.1 k) (h3.1 k) b3) hk))
  have third : f k (c k) < m :=
    lt_of_le_of_lt (le_trans (bound f c k) h3.2.2) (under f z i j k m cover
      (lt_of_le_of_lt ((inc i).monotoneOn (h3.2.1 i) (h1.1 i) c1) first)
      (lt_of_le_of_lt ((inc j).monotoneOn (h3.2.1 j) (h2.1 j) c2) second)
      (lt_of_lt_of_le (inc k (h3.2.1 k) (h3.1 k) c3) hk))
  exact (lt_irrefl m) (max_lt first (max_lt second third))

-- All scored error integers use 1e-30 units.
def chosen : Menu -> Row
  | .R022 => row 92363799703193720000000 54 59 -- key 17
  | .R104 => row 15122158623254706000000 70 74 -- key 313
  | .R008 => row 315397720702312600000000 27 23 -- key 2
  | .Q132 => row 23781643757565040000000 22532 36 -- key 123
  | .D106 => row 1572610621308800800000 17413 85 -- key 163
  | .D035 => row 5005651530038689000000 14339 74 -- key 37
  | .D136 => row 4338551341926063000000 26628 69 -- key 122
  | .Q001 => row 5728551566065331000000 30728 48 -- key 795
  | .Q044 => row 17479545763324025000000 26628 39 -- key 683
  | .Q009 => row 48657719923366890000000 16386 28 -- key 11
  | .R061 => row 21734041696430242000000 155 47 -- key 199
  | .I004 => row 74584152561056500000000 26628 39 -- key 123
  | .P103 => row 1098691531167457300000 49154 37 -- key 12
  | .R026 => row 105964794025791710000000 129 35 -- key 327
  | .R160 => row 714503367311009600000000 65 30 -- key 4
  | .D008 => row 6400853985625710600000 24580 68 -- key 66
  | .D124 => row 2634388327638911600000 28676 73 -- key 122
  | .P073 => row 10330448248282874000000 17412 49 -- key 682

/-- Only the comparisons used by the obstruction are required. -/
structure Explains (levels : Axis -> Set Nat) (c : Menu -> Color) (f : Color -> Scale S) : Prop where
  hD008_11 : Allows levels (f (c .D008)) (chosen .D008) (row 5371903640482465000000 28674 47)
  hD008_94 : Allows levels (f (c .D008)) (chosen .D008) (row 7799814619776265000000 24579 66)
  hD008_123 : Allows levels (f (c .D008)) (chosen .D008) (row 3219088048235974600000 45060 63)
  hD035_10 : Allows levels (f (c .D035)) (chosen .D035) (row 3418776541790904000000 18434 55)
  hD035_51 : Allows levels (f (c .D035)) (chosen .D035) (row 6558855828089725000000 12291 67)
  hD035_52 : Allows levels (f (c .D035)) (chosen .D035) (row 1640967601410579500000 24579 67)
  hD035_79 : Allows levels (f (c .D035)) (chosen .D035) (row 1673804515636846700000 15363 76)
  hD106_10 : Allows levels (f (c .D106)) (chosen .D106) (row 1761021826713623700000 20482 57)
  hD106_24 : Allows levels (f (c .D106)) (chosen .D106) (row 1139780982086122800000 26627 68)
  hD106_121 : Allows levels (f (c .D106)) (chosen .D106) (row 2190913140807120400000 14340 73)
  hD106_122 : Allows levels (f (c .D106)) (chosen .D106) (row 547539602689152000000 28676 73)
  hD124_10 : Allows levels (f (c .D124)) (chosen .D124) (row 3357173122487181700000 20482 57)
  hD124_11 : Allows levels (f (c .D124)) (chosen .D124) (row 839244296385884300000 40962 57)
  hD136_52 : Allows levels (f (c .D136)) (chosen .D136) (row 4364338443939404600000 24579 65)
  hD136_457 : Allows levels (f (c .D136)) (chosen .D136) (row 3395621088213459000000 15366 85)
  hI004_11 : Allows levels (f (c .I004)) (chosen .I004) (row 538792483418977300000000 18434 30)
  hI004_12 : Allows levels (f (c .I004)) (chosen .I004) (row 134698061613427680000000 36866 30)
  hI004_682 : Allows levels (f (c .I004)) (chosen .I004) (row 4326290371719486000000 14340 41)
  hI004_683 : Allows levels (f (c .I004)) (chosen .I004) (row 1081575944235939600000 28676 41)
  hP073_10 : Allows levels (f (c .P073)) (chosen .P073) (row 16637685093012386000000 12290 38)
  hP073_11 : Allows levels (f (c .P073)) (chosen .P073) (row 4157470872741842000000 24578 38)
  hP073_12 : Allows levels (f (c .P073)) (chosen .P073) (row 1039245654831345600000 49154 38)
  hP103_11 : Allows levels (f (c .P103)) (chosen .P103) (row 4394759725274275500000 24578 37)
  hP103_683 : Allows levels (f (c .P103)) (chosen .P103) (row 3607077111491813000000 34820 48)
  hP103_795 : Allows levels (f (c .P103)) (chosen .P103) (row 2196700460142562600000 38920 57)
  hQ001_11 : Allows levels (f (c .Q001)) (chosen .Q001) (row 9786918289249697000000 16386 28)
  hQ001_12 : Allows levels (f (c .Q001)) (chosen .Q001) (row 2446725967326034000000 32770 28)
  hQ001_24 : Allows levels (f (c .Q001)) (chosen .Q001) (row 977879540012182500000 28675 68)
  hQ009_123 : Allows levels (f (c .Q009)) (chosen .Q009) (row 19354011311807534000000 24580 37)
  hQ009_682 : Allows levels (f (c .Q009)) (chosen .Q009) (row 190585309467805930000 13316 39)
  hQ009_683 : Allows levels (f (c .Q009)) (chosen .Q009) (row 47646532572764730000 26628 39)
  hQ044_66 : Allows levels (f (c .Q044)) (chosen .Q044) (row 4550602065495953500000 22531 56)
  hQ044_123 : Allows levels (f (c .Q044)) (chosen .Q044) (row 29268112613389848000000 24580 37)
  hQ044_459 : Allows levels (f (c .Q044)) (chosen .Q044) (row 7988846677145625000000 28678 48)
  hQ132_11 : Allows levels (f (c .Q132)) (chosen .Q132) (row 45427170669133320000000 14338 27)
  hQ132_12 : Allows levels (f (c .Q132)) (chosen .Q132) (row 11356810601125270000000 28674 27)
  hQ132_234 : Allows levels (f (c .Q132)) (chosen .Q132) (row 13602695486729843000000 14346 54)
  hR008_3 : Allows levels (f (c .R008)) (chosen .R008) (row 100000000000000000 36 23)
  hR022_2 : Allows levels (f (c .R022)) (chosen .R022) (row 100000000000000000 69 52)
  hR022_25 : Allows levels (f (c .R022)) (chosen .R022) (row 100172901177873160000000 52 56)
  hR026_71 : Allows levels (f (c .R026)) (chosen .R026) (row 208035618483400310000000 113 32)
  hR026_135 : Allows levels (f (c .R026)) (chosen .R026) (row 24378826144688434000 140 44)
  hR061_245 : Allows levels (f (c .R061)) (chosen .R061) (row 100000000000000000 135 50)
  hR061_503 : Allows levels (f (c .R061)) (chosen .R061) (row 100000000000000000 171 45)
  hR104_2 : Allows levels (f (c .R104)) (chosen .R104) (row 100000000000000000 81 57)
  hR104_89 : Allows levels (f (c .R104)) (chosen .R104) (row 19805777530044876000000 69 69)
  hR160_5 : Allows levels (f (c .R160)) (chosen .R160) (row 100000000000000000 78 30)

/-- Derive each exclusion from the numerical comparisons above. -/
theorem exclusions (c : Menu -> Color) (f : Color -> Scale S)
    (inc : forall k i, StrictMonoOn (f k i) (levels i)) (yes : Explains levels c f) :
    Pairs c /\ Triples c := by
  constructor
  . constructor
    . -- D008 D124
      intro same
      apply block (inc (c .D008)) 0 1 2 (by decide)
        yes.hD008_11
        (transfer yes.hD124_10 same.symm)
        (transfer yes.hD124_10 same.symm)
      all_goals decide
    . -- D008 P073
      intro same
      apply block (inc (c .D008)) 0 1 2 (by decide)
        (transfer yes.hP073_11 same.symm)
        yes.hD008_94
        yes.hD008_94
      all_goals decide
    . -- D008 P103
      intro same
      apply block (inc (c .D008)) 0 1 2 (by decide)
        yes.hD008_123
        (transfer yes.hP103_795 same.symm)
        yes.hD008_123
      all_goals decide
    . -- D008 Q001
      intro same
      apply block (inc (c .D008)) 0 2 1 (by decide)
        yes.hD008_11
        yes.hD008_11
        (transfer yes.hQ001_24 same.symm)
      all_goals decide
    . -- D008 R008
      intro same
      apply block (inc (c .D008)) 0 1 2 (by decide)
        (transfer yes.hR008_3 same.symm)
        yes.hD008_94
        yes.hD008_94
      all_goals decide
    . -- D008 R026
      intro same
      apply block (inc (c .D008)) 0 1 2 (by decide)
        (transfer yes.hR026_135 same.symm)
        yes.hD008_94
        yes.hD008_94
      all_goals decide
    . -- D008 R061
      intro same
      apply block (inc (c .D008)) 0 1 2 (by decide)
        (transfer yes.hR061_245 same.symm)
        yes.hD008_94
        yes.hD008_94
      all_goals decide
    . -- D008 R160
      intro same
      apply block (inc (c .D008)) 0 1 2 (by decide)
        (transfer yes.hR160_5 same.symm)
        yes.hD008_94
        yes.hD008_94
      all_goals decide
    . -- D035 D136
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        yes.hD035_52
        (transfer yes.hD136_52 same.symm)
        yes.hD035_52
      all_goals decide
    . -- D035 Q001
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hQ001_24 same.symm)
        (transfer yes.hQ001_24 same.symm)
        yes.hD035_52
      all_goals decide
    . -- D035 D106
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        yes.hD035_79
        (transfer yes.hD106_121 same.symm)
        (transfer yes.hD106_121 same.symm)
      all_goals decide
    . -- D106 D136
      intro same
      apply block (inc (c .D106)) 2 0 1 (by decide)
        yes.hD106_24
        (transfer yes.hD136_457 same.symm)
        (transfer yes.hD136_457 same.symm)
      all_goals decide
    . -- D106 Q001
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hQ001_24 same.symm)
        (transfer yes.hQ001_24 same.symm)
        yes.hD106_122
      all_goals decide
    . -- D124 P073
      intro same
      apply block (inc (c .D124)) 0 1 2 (by decide)
        (transfer yes.hP073_11 same.symm)
        yes.hD124_10
        yes.hD124_10
      all_goals decide
    . -- D124 P103
      intro same
      apply block (inc (c .D124)) 0 1 2 (by decide)
        yes.hD124_11
        (transfer yes.hP103_795 same.symm)
        yes.hD124_11
      all_goals decide
    . -- D124 Q001
      intro same
      apply block (inc (c .D124)) 0 1 2 (by decide)
        (transfer yes.hQ001_24 same.symm)
        (transfer yes.hQ001_24 same.symm)
        yes.hD124_10
      all_goals decide
    . -- D124 R008
      intro same
      apply block (inc (c .D124)) 0 1 2 (by decide)
        (transfer yes.hR008_3 same.symm)
        yes.hD124_10
        yes.hD124_10
      all_goals decide
    . -- D124 R026
      intro same
      apply block (inc (c .D124)) 0 1 2 (by decide)
        (transfer yes.hR026_135 same.symm)
        yes.hD124_10
        yes.hD124_10
      all_goals decide
    . -- D124 R061
      intro same
      apply block (inc (c .D124)) 0 1 2 (by decide)
        (transfer yes.hR061_245 same.symm)
        yes.hD124_10
        yes.hD124_10
      all_goals decide
    . -- D124 R160
      intro same
      apply block (inc (c .D124)) 0 1 2 (by decide)
        (transfer yes.hR160_5 same.symm)
        yes.hD124_10
        yes.hD124_10
      all_goals decide
    . -- D136 Q001
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hQ001_24 same.symm)
        (transfer yes.hQ001_24 same.symm)
        yes.hD136_52
      all_goals decide
    . -- D035 I004
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hI004_682 same.symm)
        (transfer yes.hI004_682 same.symm)
        yes.hD035_52
      all_goals decide
    . -- D106 I004
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hI004_682 same.symm)
        (transfer yes.hI004_682 same.symm)
        yes.hD106_24
      all_goals decide
    . -- D136 I004
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hI004_682 same.symm)
        (transfer yes.hI004_682 same.symm)
        yes.hD136_52
      all_goals decide
    . -- I004 Q001
      intro same
      apply block (inc (c .I004)) 0 1 2 (by decide)
        yes.hI004_683
        (transfer yes.hQ001_11 same.symm)
        (transfer yes.hQ001_11 same.symm)
      all_goals decide
    . -- I004 R022
      intro same
      apply block (inc (c .I004)) 0 1 2 (by decide)
        (transfer yes.hR022_2 same.symm)
        yes.hI004_682
        (transfer yes.hR022_2 same.symm)
      all_goals decide
    . -- I004 R061
      intro same
      apply block (inc (c .I004)) 0 1 2 (by decide)
        yes.hI004_682
        yes.hI004_682
        (transfer yes.hR061_503 same.symm)
      all_goals decide
    . -- I004 R104
      intro same
      apply block (inc (c .I004)) 0 1 2 (by decide)
        yes.hI004_682
        yes.hI004_682
        (transfer yes.hR104_2 same.symm)
      all_goals decide
    . -- P073 P103
      intro same
      apply block (inc (c .P073)) 0 1 2 (by decide)
        yes.hP073_11
        (transfer yes.hP103_683 same.symm)
        yes.hP073_12
      all_goals decide
    . -- P073 Q001
      intro same
      apply block (inc (c .P073)) 0 1 2 (by decide)
        yes.hP073_11
        (transfer yes.hQ001_11 same.symm)
        yes.hP073_11
      all_goals decide
    . -- P073 R008
      intro same
      apply block (inc (c .P073)) 0 1 2 (by decide)
        (transfer yes.hR008_3 same.symm)
        yes.hP073_10
        yes.hP073_10
      all_goals decide
    . -- P073 R026
      intro same
      apply block (inc (c .P073)) 0 1 2 (by decide)
        (transfer yes.hR026_135 same.symm)
        yes.hP073_10
        yes.hP073_10
      all_goals decide
    . -- P073 R061
      intro same
      apply block (inc (c .P073)) 0 1 2 (by decide)
        (transfer yes.hR061_503 same.symm)
        yes.hP073_10
        yes.hP073_10
      all_goals decide
    . -- P073 R160
      intro same
      apply block (inc (c .P073)) 0 1 2 (by decide)
        (transfer yes.hR160_5 same.symm)
        yes.hP073_10
        yes.hP073_10
      all_goals decide
    . -- P103 Q001
      intro same
      apply block (inc (c .P103)) 0 1 2 (by decide)
        (transfer yes.hQ001_12 same.symm)
        yes.hP103_11
        (transfer yes.hQ001_12 same.symm)
      all_goals decide
    . -- P103 R022
      intro same
      apply block (inc (c .P103)) 0 1 2 (by decide)
        (transfer yes.hR022_2 same.symm)
        yes.hP103_795
        (transfer yes.hR022_2 same.symm)
      all_goals decide
    . -- P103 R061
      intro same
      apply block (inc (c .P103)) 0 1 2 (by decide)
        (transfer yes.hR061_503 same.symm)
        yes.hP103_11
        (transfer yes.hR061_503 same.symm)
      all_goals decide
    . -- P103 R104
      intro same
      apply block (inc (c .P103)) 0 1 2 (by decide)
        (transfer yes.hR104_2 same.symm)
        yes.hP103_795
        (transfer yes.hR104_2 same.symm)
      all_goals decide
    . -- D035 Q009
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hQ009_682 same.symm)
        (transfer yes.hQ009_682 same.symm)
        yes.hD035_51
      all_goals decide
    . -- D106 Q009
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hQ009_682 same.symm)
        yes.hD106_121
        yes.hD106_121
      all_goals decide
    . -- D136 Q009
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hQ009_682 same.symm)
        yes.hD136_52
        yes.hD136_52
      all_goals decide
    . -- Q001 Q009
      intro same
      apply block (inc (c .Q001)) 0 1 2 (by decide)
        (transfer yes.hQ009_683 same.symm)
        yes.hQ001_11
        yes.hQ001_11
      all_goals decide
    . -- Q009 Q044
      intro same
      apply block (inc (c .Q009)) 0 1 2 (by decide)
        yes.hQ009_123
        (transfer yes.hQ044_123 same.symm)
        (transfer yes.hQ044_123 same.symm)
      all_goals decide
    . -- Q009 R022
      intro same
      apply block (inc (c .Q009)) 0 1 2 (by decide)
        (transfer yes.hR022_2 same.symm)
        yes.hQ009_682
        (transfer yes.hR022_2 same.symm)
      all_goals decide
    . -- Q009 R104
      intro same
      apply block (inc (c .Q009)) 0 1 2 (by decide)
        yes.hQ009_682
        yes.hQ009_682
        (transfer yes.hR104_2 same.symm)
      all_goals decide
    . -- D035 Q044
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hQ044_66 same.symm)
        (transfer yes.hQ044_66 same.symm)
        yes.hD035_52
      all_goals decide
    . -- D106 Q044
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hQ044_66 same.symm)
        (transfer yes.hQ044_66 same.symm)
        yes.hD106_24
      all_goals decide
    . -- D136 Q044
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hQ044_66 same.symm)
        (transfer yes.hQ044_66 same.symm)
        yes.hD136_52
      all_goals decide
    . -- Q001 Q044
      intro same
      apply block (inc (c .Q001)) 1 2 0 (by decide)
        yes.hQ001_11
        yes.hQ001_11
        (transfer yes.hQ044_459 same.symm)
      all_goals decide
    . -- Q044 R008
      intro same
      apply block (inc (c .Q044)) 0 1 2 (by decide)
        (transfer yes.hR008_3 same.symm)
        yes.hQ044_123
        yes.hQ044_123
      all_goals decide
    . -- Q044 R022
      intro same
      apply block (inc (c .Q044)) 0 1 2 (by decide)
        (transfer yes.hR022_2 same.symm)
        yes.hQ044_66
        (transfer yes.hR022_2 same.symm)
      all_goals decide
    . -- Q044 R104
      intro same
      apply block (inc (c .Q044)) 0 1 2 (by decide)
        yes.hQ044_66
        yes.hQ044_66
        (transfer yes.hR104_2 same.symm)
      all_goals decide
    . -- D035 Q132
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hQ132_234 same.symm)
        (transfer yes.hQ132_234 same.symm)
        yes.hD035_10
      all_goals decide
    . -- D106 Q132
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hQ132_234 same.symm)
        (transfer yes.hQ132_234 same.symm)
        yes.hD106_10
      all_goals decide
    . -- D136 Q132
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hQ132_234 same.symm)
        yes.hD136_52
        yes.hD136_52
      all_goals decide
    . -- Q001 Q132
      intro same
      apply block (inc (c .Q001)) 0 1 2 (by decide)
        (transfer yes.hQ132_12 same.symm)
        yes.hQ001_11
        yes.hQ001_11
      all_goals decide
    . -- D035 R008
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hR008_3 same.symm)
        yes.hD035_51
        yes.hD035_51
      all_goals decide
    . -- D106 R008
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hR008_3 same.symm)
        yes.hD106_121
        yes.hD106_121
      all_goals decide
    . -- D136 R008
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hR008_3 same.symm)
        yes.hD136_52
        yes.hD136_52
      all_goals decide
    . -- Q001 R008
      intro same
      apply block (inc (c .Q001)) 0 1 2 (by decide)
        (transfer yes.hR008_3 same.symm)
        yes.hQ001_11
        yes.hQ001_11
      all_goals decide
    . -- Q132 R008
      intro same
      apply block (inc (c .Q132)) 0 1 2 (by decide)
        (transfer yes.hR008_3 same.symm)
        yes.hQ132_11
        yes.hQ132_11
      all_goals decide
    . -- D035 R022
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hR022_2 same.symm)
        yes.hD035_51
        yes.hD035_51
      all_goals decide
    . -- D106 R022
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hR022_2 same.symm)
        yes.hD106_121
        yes.hD106_121
      all_goals decide
    . -- D136 R022
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hR022_2 same.symm)
        yes.hD136_52
        yes.hD136_52
      all_goals decide
    . -- Q001 R022
      intro same
      apply block (inc (c .Q001)) 0 1 2 (by decide)
        (transfer yes.hR022_2 same.symm)
        yes.hQ001_11
        (transfer yes.hR022_2 same.symm)
      all_goals decide
    . -- Q132 R022
      intro same
      apply block (inc (c .Q132)) 0 1 2 (by decide)
        (transfer yes.hR022_2 same.symm)
        yes.hQ132_234
        (transfer yes.hR022_2 same.symm)
      all_goals decide
    . -- R008 R022
      intro same
      apply block (inc (c .R008)) 0 1 2 (by decide)
        yes.hR008_3
        (transfer yes.hR022_25 same.symm)
        (transfer yes.hR022_25 same.symm)
      all_goals decide
    . -- R022 R104
      intro same
      apply block (inc (c .R022)) 0 1 2 (by decide)
        yes.hR022_2
        (transfer yes.hR104_89 same.symm)
        (transfer yes.hR104_89 same.symm)
      all_goals decide
    . -- D035 R026
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hR026_135 same.symm)
        yes.hD035_51
        yes.hD035_51
      all_goals decide
    . -- D106 R026
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hR026_135 same.symm)
        yes.hD106_121
        yes.hD106_121
      all_goals decide
    . -- D136 R026
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hR026_135 same.symm)
        yes.hD136_52
        yes.hD136_52
      all_goals decide
    . -- Q001 R026
      intro same
      apply block (inc (c .Q001)) 0 1 2 (by decide)
        (transfer yes.hR026_135 same.symm)
        yes.hQ001_11
        yes.hQ001_11
      all_goals decide
    . -- R008 R026
      intro same
      apply block (inc (c .R008)) 0 1 2 (by decide)
        yes.hR008_3
        (transfer yes.hR026_71 same.symm)
        (transfer yes.hR026_71 same.symm)
      all_goals decide
    . -- D035 R061
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hR061_245 same.symm)
        yes.hD035_51
        yes.hD035_51
      all_goals decide
    . -- D106 R061
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hR061_245 same.symm)
        yes.hD106_121
        yes.hD106_121
      all_goals decide
    . -- D136 R061
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hR061_245 same.symm)
        yes.hD136_52
        yes.hD136_52
      all_goals decide
    . -- Q001 R061
      intro same
      apply block (inc (c .Q001)) 0 1 2 (by decide)
        (transfer yes.hR061_503 same.symm)
        yes.hQ001_11
        yes.hQ001_11
      all_goals decide
    . -- Q009 R061
      intro same
      apply block (inc (c .Q009)) 0 1 2 (by decide)
        yes.hQ009_682
        yes.hQ009_682
        (transfer yes.hR061_503 same.symm)
      all_goals decide
    . -- R022 R061
      intro same
      apply block (inc (c .R022)) 0 1 2 (by decide)
        yes.hR022_2
        (transfer yes.hR061_245 same.symm)
        yes.hR022_2
      all_goals decide
    . -- R061 R104
      intro same
      apply block (inc (c .R061)) 0 1 2 (by decide)
        yes.hR061_245
        yes.hR061_245
        (transfer yes.hR104_2 same.symm)
      all_goals decide
    . -- D035 R104
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hR104_2 same.symm)
        yes.hD035_51
        (transfer yes.hR104_2 same.symm)
      all_goals decide
    . -- D106 R104
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hR104_2 same.symm)
        yes.hD106_121
        yes.hD106_121
      all_goals decide
    . -- D136 R104
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hR104_2 same.symm)
        yes.hD136_52
        (transfer yes.hR104_2 same.symm)
      all_goals decide
    . -- Q001 R104
      intro same
      apply block (inc (c .Q001)) 0 1 2 (by decide)
        (transfer yes.hR104_2 same.symm)
        yes.hQ001_24
        (transfer yes.hR104_2 same.symm)
      all_goals decide
    . -- Q132 R104
      intro same
      apply block (inc (c .Q132)) 0 1 2 (by decide)
        yes.hQ132_234
        yes.hQ132_234
        (transfer yes.hR104_2 same.symm)
      all_goals decide
    . -- R008 R104
      intro same
      apply block (inc (c .R008)) 0 1 2 (by decide)
        yes.hR008_3
        (transfer yes.hR104_89 same.symm)
        (transfer yes.hR104_89 same.symm)
      all_goals decide
    . -- D035 R160
      intro same
      apply block (inc (c .D035)) 0 1 2 (by decide)
        (transfer yes.hR160_5 same.symm)
        yes.hD035_51
        yes.hD035_51
      all_goals decide
    . -- D106 R160
      intro same
      apply block (inc (c .D106)) 0 1 2 (by decide)
        (transfer yes.hR160_5 same.symm)
        yes.hD106_121
        yes.hD106_121
      all_goals decide
    . -- D136 R160
      intro same
      apply block (inc (c .D136)) 0 1 2 (by decide)
        (transfer yes.hR160_5 same.symm)
        yes.hD136_52
        yes.hD136_52
      all_goals decide
    . -- I004 R160
      intro same
      apply block (inc (c .I004)) 0 1 2 (by decide)
        (transfer yes.hR160_5 same.symm)
        yes.hI004_11
        yes.hI004_11
      all_goals decide
    . -- Q001 R160
      intro same
      apply block (inc (c .Q001)) 0 1 2 (by decide)
        (transfer yes.hR160_5 same.symm)
        yes.hQ001_11
        yes.hQ001_11
      all_goals decide
    . -- Q132 R160
      intro same
      apply block (inc (c .Q132)) 0 1 2 (by decide)
        (transfer yes.hR160_5 same.symm)
        yes.hQ132_11
        yes.hQ132_11
      all_goals decide
    . -- R026 R160
      intro same
      apply block (inc (c .R026)) 0 1 2 (by decide)
        (transfer yes.hR160_5 same.symm)
        yes.hR026_71
        yes.hR026_71
      all_goals decide
  . constructor
    . -- I004 P103 R008
      intro same
      apply block (inc (c .I004)) 0 1 2 (by decide)
        (transfer yes.hR008_3 same.2.symm)
        (transfer yes.hP103_11 same.1.symm)
        yes.hI004_12
      all_goals decide
    . -- Q044 R026 R061
      intro same
      apply block (inc (c .Q044)) 0 1 2 (by decide)
        (transfer yes.hR026_135 same.1.symm)
        yes.hQ044_123
        (transfer yes.hR061_503 same.2.symm)
      all_goals decide

/-- No eight common triples of increasing scales suffice, even allowing ties. -/
theorem nine {levels : Axis -> Set Nat} (c : Menu -> Color) (f : Color -> Scale S)
    (inc : forall k i, StrictMonoOn (f k i) (levels i)) : Not (Explains levels c f) := by
  intro yes
  have both := exclusions c f inc yes
  exact noEight c both.1 both.2

end Connections.NineScales
