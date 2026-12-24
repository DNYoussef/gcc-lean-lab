import HalfFrame

/- Two triangles with a common edge length. Six of the nine cross
   distances equal that length. The three remaining pairs must each
   have distinct endpoints. This forces a common diagonal midpoint
   in three dimensions. Comparing two such configurations on a shared
   triangle gives the obstruction to five congruent pieces. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement
open Synergetics

structure Oct (r : Real) (a b c x y z : Point) : Prop where
  ax : Ne x a
  by' : Ne y b
  cz : Ne z c
  ab : Four r a x b y
  bc : Four r b y c z
  ca : Four r c z a x

namespace Oct
variable {r : Real} {a b c x y z : Point}

theorem turn (o : Oct r a b c x y z) : Oct r b c a y z x :=
  Oct.mk o.by' o.cz o.ax o.bc o.ca o.ab

theorem axes (o : Oct r a b c x y z) : Basis3 (x-a) (y-b) (z-c) :=
  Basis3.mk (nonzero o.ax) (nonzero o.by') (nonzero o.cz)
    o.ab.perpendicular o.bc.perpendicular o.ca.perpendicular

theorem midpoint (o : Oct r a b c x y z) : x+a = y+b := by
  apply sub_eq_zero.mp
  apply o.axes.zero
  exact o.ab.bisectors
  have b0 := o.ab.swap.bisectors
  rw [dotProduct_sub] at b0
  rw [dotProduct_sub]
  linarith only [b0]
  have c0 := o.bc.swap.bisectors
  have c1 := o.ca.bisectors
  rw [dotProduct_sub] at c0 c1
  rw [dotProduct_sub]
  linarith only [c0,c1]

theorem diagonal (o : Oct r a b c x y z) : sq (x-a) = 4*r := by
  have f := o.ab.lengths o.midpoint
  have g := o.bc.lengths o.turn.midpoint
  have h := o.ca.lengths o.turn.turn.midpoint
  linarith only [f,g,h]

-- Pull every matched vertex from the first triangle to the second.
-- The displacement is the same for all three vertices.
variable {u v w : Point}

theorem displacement (o : Oct r a b c x y z) (e : Oct r a b c u v w) :
    x-u = y-v := by
  funext i
  have p := congrFun o.midpoint i
  have q := congrFun e.midpoint i
  simp only [Pi.add_apply] at p q
  change x i - u i = y i - v i
  linarith only [p,q]

theorem projection (o : Oct r a b c x y z) (e : Oct r a b c u v w) :
    2 * dotProduct (x-a) (x-u) = sq (x-u) := by
  have l : sq ((x-a)-(x-u)) = sq (x-a) := by
    rw [show (x-a)-(x-u) = u-a by abel, e.diagonal, o.diagonal]
  unfold sq at l
  rw [sub_dotProduct,dotProduct_sub (x-a) (x-a) (x-u),
    dotProduct_sub (x-u) (x-a) (x-u),dotProduct_comm (x-u) (x-a)] at l
  unfold sq
  linarith only [l]

-- Let s be the squared distance between matching vertices. All three
-- diagonal projections are s/2. The axes have squared length 4*r, since
-- edgeSq is half squared length. This forces s = 16*r/3 for s nonzero.
theorem gap (o : Oct r a b c x y z) (e : Oct r a b c u v w)
    (h : Ne x u) : 3 * sq (x-u) = 16*r := by
  have f := o.projection e
  have g := o.turn.projection e.turn
  have l := o.turn.turn.projection e.turn.turn
  rw [<- o.displacement e] at g
  rw [o.turn.turn.displacement e.turn.turn] at l
  let d := x-u
  let s := sq d
  let q := (x-a)+(y-b)+(z-c)
  have eq : HSMul.hSMul (8*r) d - HSMul.hSMul s q = 0 := by
    apply o.axes.zero
    all_goals
      dsimp only [q,d]
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, dotProduct_add, dotProduct_add]
    rw [o.axes.uv,dotProduct_comm (x-a) (z-c),o.axes.wu]
    rw [show dotProduct (x-a) (x-a) = 4*r from o.diagonal]
    unfold s d
    linear_combination 4*r*f
    rw [dotProduct_comm (y-b) (x-a),o.axes.uv,o.axes.vw]
    rw [show dotProduct (y-b) (y-b) = 4*r from o.turn.diagonal]
    unfold s d
    linear_combination 4*r*g
    rw [o.axes.wu,dotProduct_comm (z-c) (y-b),o.axes.vw]
    rw [show dotProduct (z-c) (z-c) = 4*r from o.turn.turn.diagonal]
    unfold s d
    linear_combination 4*r*l
  have pr : 2 * dotProduct q d = 3 * s := by
    unfold q s d
    rw [add_dotProduct,add_dotProduct]
    linarith only [f,g,l]
  have h0 : dotProduct (HSMul.hSMul (8*r) d - HSMul.hSMul s q) d = 0 := by
    rw [eq,zero_dotProduct]
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at h0
  change 8*r*s - s*dotProduct q d = 0 at h0
  have eq0 : s * (3*s - 16*r) = 0 := by
    linear_combination -s * pr - 2*h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq0).resolve_left (nonzero h))

end Oct
end Fuller.Placement
