import CausalCost
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! A test of direct Euclidean prices. Restricting the allowed links can
make flat placements look like samples of a spherical distance function. -/
set_option autoImplicit false
noncomputable section
namespace Observer.CurvatureTest

open Observer.CausalCost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]

/-- Euler's quadrilateral identity. The defect is the squared norm
of twice the displacement of the two diagonal midpoints. -/
theorem quadrilateral (a b c d : E) :
    dist a c ^ 2 + dist b d ^ 2 + norm (a+c-(b+d)) ^ 2 =
    dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  simp only [dist_eq_norm, norm_sub_sq_real, norm_add_sq_real,
    inner_add_left, inner_add_right, real_inner_comm c b, real_inner_comm a d]
  ring

abbrev Site := Prod Bool Bool

def bit (x : Bool) : Real := if x then 1 else 0

def route (i j : Site) : Real :=
  |bit i.1 - bit j.1| + |bit i.2 - bit j.2|

def tolerance : Real := 3 * Real.sqrt 2 - 4

theorem tolerance_pos : 0 < tolerance := by
  unfold tolerance
  nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) <= 2), Real.sqrt_nonneg 2]

def Fits (p : Site -> E) (e : Real) : Prop :=
  forall i j, |dist (p i) (p j) - route i j| <= e

theorem obstruction {p : Site -> E} {e : Real} (h : Fits p e) : tolerance <= e := by
  let a : Site := (false,false)
  let b : Site := (true,false)
  let c : Site := (true,true)
  let d : Site := (false,true)
  by_contra! small
  have sq := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
  have pos := Real.sqrt_nonneg 2
  unfold tolerance at small
  have upper (i j : Site) (s : route i j = 1) :
      dist (p i) (p j) ^ 2 <= (1+e)^2 := by
    have u := (abs_le.mp (h i j)).2
    gcongr
    linarith
  have lower (i j : Site) (s : route i j = 2) :
      (2-e)^2 <= dist (p i) (p j) ^ 2 := by
    have l := (abs_le.mp (h i j)).1
    gcongr <;> nlinarith
  have bounds : 2*(2-e)^2 <= 4*(1+e)^2 := by
    linarith only [quadrilateral (p a) (p b) (p c) (p d),
      sq_nonneg (norm (p a+p c-(p b+p d))),
      upper a b (by norm_num [route,bit,a,b]), upper b c (by norm_num [route,bit,b,c]),
      upper c d (by norm_num [route,bit,c,d]), upper d a (by norm_num [route,bit,d,a]),
      lower a c (by norm_num [route,bit,a,c]), lower b d (by norm_num [route,bit,b,d])]
  have nonneg := (abs_nonneg _).trans (h a a)
  nlinarith [mul_pos (sub_pos.mpr small) (show 0 < 3 * Real.sqrt 2 + 4 + e by linarith)]

abbrev Plane := WithLp 2 (Prod Real Real)

def square (s : Real) (i : Site) : Plane :=
  WithLp.toLp 2 (s * bit i.1, s * bit i.2)

theorem square_dist (s : Real) (i j : Site) :
    dist (square s i) (square s j) =
    Real.sqrt ((s * bit i.1 - s * bit j.1)^2 + (s * bit i.2 - s * bit j.2)^2) := by
  simp [WithLp.prod_dist_eq_of_L2, square, Real.dist_eq]

/-- Scaling a planar square attains the obstruction. -/
theorem sharp : Fits (square (1+tolerance)) tolerance := by
  have t := tolerance_pos
  have diag : Real.sqrt ((1+tolerance)^2 + (1+tolerance)^2) = 2-tolerance := by
    have sq := Real.sq_sqrt (by norm_num : (0 : Real) <= 2)
    unfold tolerance
    rw [show (1+(3*Real.sqrt 2 - 4))^2 + (1+(3*Real.sqrt 2 - 4))^2 =
      (2-(3*Real.sqrt 2 - 4))^2 by linarith]
    exact Real.sqrt_sq (by nlinarith)
  intro i j
  rw [square_dist]
  cases i
  rename_i x y
  cases j
  rename_i u v
  cases x <;> cases y <;> cases u <;> cases v <;>
    norm_num [route, bit, show (-tolerance + -1)^2 = (1+tolerance)^2 by ring,
      diag, Real.sqrt_sq (show 0 <= 1+tolerance by linarith)] <;>
    first | exact t.le | (apply abs_le.mpr; constructor <;> linarith)

def equatorX (i : Site) := 1 - bit i.1 - bit i.2
def equatorY (i : Site) := bit i.1 - bit i.2

/-- Unit sphere, z = 0. Angular distances in quarter-turns. -/
def arc (i j : Site) : Real :=
  Real.arccos (equatorX i * equatorX j + equatorY i * equatorY j) / (Real.pi/2)

theorem unit (i : Site) : equatorX i ^ 2 + equatorY i ^ 2 = 1 := by
  cases i
  rename_i x y
  cases x <;> cases y <;> norm_num [equatorX,equatorY,bit]

theorem same_table (i j : Site) : arc i j = route i j := by
  have pi := Real.pi_pos
  unfold arc
  apply (div_eq_iff (by positivity : Ne (Real.pi / 2) 0)).mpr
  cases i
  rename_i x y
  cases j
  rename_i u v
  cases x <;> cases y <;> cases u <;> cases v <;>
    norm_num [equatorX,equatorY,bit,route,Real.arccos_zero,Real.arccos_neg_one,
      Real.arccos_one] <;> ring

/-- Only the sides of the unit square and zero-length hops are available. -/
def Allowed (i j : Site) : Prop := i.1 = j.1 \/ i.2 = j.2

def price (i j : Site) := dist (square 1 i) (square 1 j)

theorem side_price {i j : Site} (h : Allowed i j) : price i j = route i j := by
  rw [price, square_dist, route]
  rcases h with hx | hy
  . simp [hx, Real.sqrt_sq_eq_abs]
  . simp [hy, Real.sqrt_sq_eq_abs]

/-- Even an arbitrary local encoding has to pay the full routed cost. -/
theorem restricted_floor {n m : Nat} (P : Plan Site n m) (locality : Local P)
    (sides : forall k, Allowed (P.tx k) (P.rx k)) {j : Site} (reads : Reads P j) :
    arc P.src j * n <= cost P price := by
  rw [same_table]
  have self : route P.src P.src = 0 := by simp [route]
  have k := projection P locality (route P.src) (u := P.src) (Or.inl rfl) reads
    (by rw [self]; unfold route; positivity)
  rw [self, sub_zero] at k
  refine k.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [side_price (sides i)]
  generalize P.src = a
  generalize P.tx i = b
  generalize P.rx i = c
  unfold route
  have x := abs_abs_sub_abs_le_abs_sub (bit a.1 - bit b.1) (bit a.1 - bit c.1)
  have y := abs_abs_sub_abs_le_abs_sub (bit a.2 - bit b.2) (bit a.2 - bit c.2)
  rw [sub_sub_sub_cancel_left] at x y
  rw [abs_sub_comm (bit b.1) (bit c.1), abs_sub_comm (bit b.2) (bit c.2)]
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp x, abs_le.mp y])

def forward (i j : Site) : Plan Site 1 2 where
  src := i
  tx := ![i,(j.1,i.2)]
  rx := ![(j.1,i.2),j]
  bit a _ := a 0

theorem restricted_attained (i j : Site) :
    Local (forward i j) /\ Reads (forward i j) j /\
    (forall k, Allowed ((forward i j).tx k) ((forward i j).rx k)) /\
    cost (forward i j) price = arc i j := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro k a b ne past
    fin_cases k
    . exact (ne rfl).elim
    . exact past 0 (by decide) rfl
  . right
    intro a b eq
    funext k
    fin_cases k
    exact eq 1 rfl
  . intro k
    fin_cases k
    . exact Or.inr rfl
    . exact Or.inl rfl
  . rw [same_table, cost, Fin.sum_univ_two]
    change price i (j.1,i.2) + price (j.1,i.2) j = _
    rw [side_price (i := i) (j := (j.1,i.2)) (Or.inr rfl),
      side_price (i := (j.1,i.2)) (j := j) (Or.inl rfl)]
    simp [route]

end Observer.CurvatureTest
