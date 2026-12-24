import Synergetics.Goldberg

/- Reader's question for A Fuller Explanation, chapter 16.
   Compare two direction lists under a common cap of fourteen sites.
   Does every direction on the sphere come within cosine 4/5 of a site?
   The comparison uses vertices, not edges, strength, or cost of struts.
   The octahedral list is the known cube-octahedron compound. See
   Fowler, Tarnai and Gaspar (2002), p. 2281, configuration (xii). -/

set_option autoImplicit false
noncomputable section
namespace Fuller.Cover

structure Ray where
  x : Real
  y : Real
  z : Real

def norm2 (u : Ray) := u.x^2 + u.y^2 + u.z^2
def dot (u v : Ray) := u.x*v.x + u.y*v.y + u.z*v.z

-- Unit query u. Compare to a site v without rescaling its coordinates.
-- Positive dot product is essential before squaring.
def Hit (u v : Ray) := 0 < dot u v /\ 16 * norm2 v < 25 * (dot u v)^2
def Covers {I : Type} (sites : I -> Ray) :=
  forall u : Ray, norm2 u = 1 -> exists i, Hit u (sites i)

def signed (s : Bool) (x : Real) := if s then x else -x
def align (x : Real) := decide (0 <= x)

theorem signs (x : Real) :
    signed (align x) 1 ^ 2 = 1 /\ x * signed (align x) 1 = |x| := by
  by_cases h : 0 <= x
  . simp [signed,align,h,abs_of_nonneg h]
  . simp [signed,align,h,abs_of_neg (lt_of_not_ge h)]

def turn (k : Fin 3) (x y z : Real) : Ray :=
  if k = 0 then Ray.mk x y z
  else if k = 1 then Ray.mk z x y
  else Ray.mk y z x

abbrev Fourteen := Sum (Prod (Fin 3) Bool) (Prod Bool (Prod Bool Bool))
abbrev Twelve := Prod (Fin 3) (Prod Bool Bool)

def compound : Fourteen -> Ray
  | .inl (k,s) => turn k (signed s 1) 0 0
  | .inr (a,b,c) => Ray.mk (signed a 1) (signed b 1) (signed c 1)

def phi := (1 + Real.sqrt 5) / 2
def icosa (i : Twelve) : Ray :=
  turn i.1 0 (signed i.2.1 1) (signed i.2.2 phi)

theorem budgets : Fintype.card Fourteen = 14 /\ Fintype.card Twelve = 12 := by
  simp [Fourteen,Twelve]

-- If all axis sites miss, the largest coordinate is at most 4/5 in
-- absolute value. Total absolute mass at most 7/5 can then be tight
-- only at a signed permutation of (4/5,3/5,0).
theorem large (x y z : Real) (hy : 0 <= y) (hz : 0 <= z)
    (top : x <= 4/5) (big : 7/10 < x) (small : x+y+z < 7/5) :
    x^2+y^2+z^2 < 1 := by
  have h : (y+z)^2 < (7/5-x)^2 :=
    by nlinarith [mul_pos (show 0 < 7/5-x-(y+z) by linarith) (show 0 < 7/5-x+(y+z) by linarith)]
  nlinarith [mul_nonneg (show 0 <= x - 3/5 by linarith) (sub_nonneg.mpr top)]

theorem separated (u : Ray) (hu : norm2 u = 1) :
    4/5 < |u.x| \/ 4/5 < |u.y| \/ 4/5 < |u.z| \/ 7/5 <= |u.x|+|u.y|+|u.z| := by
  have h : |u.x|^2 + |u.y|^2 + |u.z|^2 = 1 := by simpa [norm2] using hu
  by_contra! fail
  have x := abs_nonneg u.x
  have y := abs_nonneg u.y
  have z := abs_nonneg u.z
  have small := fail.2.2.2
  by_cases a : 7/10 < |u.x|
  . exact (large _ _ _ y z fail.1 a small).ne h
  by_cases b : 7/10 < |u.y|
  . linarith [large _ _ _ x z fail.2.1 b (by linarith)]
  by_cases c : 7/10 < |u.z|
  . linarith [large _ _ _ x y fail.2.2.1 c (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt a) x,
    mul_le_mul_of_nonneg_left (le_of_not_gt b) y,
    mul_le_mul_of_nonneg_left (le_of_not_gt c) z]

theorem compoundCovers : Covers compound := by
  intro u hu
  have x := signs u.x
  have y := signs u.y
  have z := signs u.z
  rcases separated u hu with a | b | c | d
  . refine Exists.intro (Sum.inl (0, align u.x)) ?_
    simp [Hit,dot,norm2,compound,turn,x.1,x.2]
    constructor
    . intro he
      norm_num [he] at a
    . nlinarith [abs_nonneg u.x]
  . refine Exists.intro (Sum.inl (1, align u.y)) ?_
    simp [Hit,dot,norm2,compound,turn,y.1,y.2]
    constructor
    . intro he
      norm_num [he] at b
    . nlinarith [abs_nonneg u.y]
  . refine Exists.intro (Sum.inl (2, align u.z)) ?_
    simp [Hit,dot,norm2,compound,turn,z.1,z.2]
    constructor
    . intro he
      norm_num [he] at c
    . nlinarith [abs_nonneg u.z]
  . refine Exists.intro (Sum.inr (align u.x, align u.y, align u.z)) ?_
    simp only [Hit,dot,norm2,compound,x.1,x.2,y.1,y.2,z.1,z.2]
    constructor <;> nlinarith

-- A face-center direction misses all twelve sites of the regular icosahedron.
def pole : Ray := Ray.mk (Real.sqrt 3/3) (Real.sqrt 3/3) (Real.sqrt 3/3)

theorem poleUnit : norm2 pole = 1 := by
  unfold norm2 pole
  dsimp
  nlinarith [Real.sq_sqrt (show (0:Real) <= 3 by norm_num)]

theorem poleMiss (i : Twelve) : 25 * (dot pole (icosa i))^2 < 16 * norm2 (icosa i) := by
  have hh := Real.sq_sqrt (show (0:Real) <= 5 by norm_num)
  have eq : phi^2 = phi + 1 := by unfold phi; nlinarith
  have pos : 0 < phi := by unfold phi; linarith [Real.sqrt_nonneg 5]
  have ub : phi < 5/3 := by unfold phi; nlinarith
  let x := signed i.2.1 1
  let y := signed i.2.2 phi
  have pair : x^2 = 1 /\ y^2 = phi^2 /\ (x+y)^2 <= (1+phi)^2 := by
    dsimp [x,y,signed]
    split_ifs <;> refine And.intro ?_ (And.intro ?_ ?_) <;> nlinarith
  have a : dot pole (icosa i) = Real.sqrt 3 / 3 * (x+y) := by
    simp only [dot,icosa,turn,pole,x,y]
    split_ifs <;> dsimp <;> ring
  have b : norm2 (icosa i) = x^2+y^2 := by
    simp only [norm2,icosa,turn,x,y]
    split_ifs <;> dsimp <;> ring
  rw [a,b,mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:Real) <= 3)]
  nlinarith [pair.1,pair.2.1,pair.2.2]

theorem separation : Covers compound /\ Not (Covers icosa) := by
  refine And.intro compoundCovers ?_
  intro all
  apply Exists.elim (all pole poleUnit)
  intro i ok
  exact (poleMiss i).not_ge (le_of_lt ok.2)

end Fuller.Cover
