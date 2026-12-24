import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BalancedRectangle
noncomputable section

structure Rect where
  x0 : Real
  x1 : Real
  y0 : Real
  y1 : Real
  orderedX : x0 <= x1
  orderedY : y0 <= y1

abbrev Surface := Real -> Real -> Real
abbrev InX (B : Rect) (x : Real) := B.x0 <= x /\ x <= B.x1
abbrev InY (B : Rect) (y : Real) := B.y0 <= y /\ y <= B.y1

def inc (H : Surface) (u v w z : Real) : Real :=
  H u w - H u z - H v w + H v z

def full (B : Rect) (H : Surface) := inc H B.x0 B.x1 B.y0 B.y1

def Super (B : Rect) (H : Surface) : Prop :=
  forall u v w z, B.x0 <= u -> u <= v -> v <= B.x1 ->
    B.y0 <= w -> w <= z -> z <= B.y1 -> 0 <= inc H u v w z

theorem superOfStrict (B : Rect) (H : Surface)
    (h : forall u v w z, B.x0 <= u -> u < v -> v <= B.x1 ->
      B.y0 <= w -> w < z -> z <= B.y1 -> 0 <= inc H u v w z) : Super B H := by
  intro u v w z hu huv hv hw hwz hz
  rcases lt_or_eq_of_le huv with h1 | h1
  case inl =>
    rcases lt_or_eq_of_le hwz with h2 | h2
    case inl => exact h u v w z hu h1 hv hw h2 hz
    case inr => subst z; unfold inc; linarith
  case inr => subst v; unfold inc; linarith

def rowPart (B : Rect) (H : Surface) (x : Real) : Real :=
  (H x B.y0 + H x B.y1) / 2

def colPart (B : Rect) (H : Surface) (y : Real) : Real :=
  (H B.x0 y + H B.x1 y) / 2 -
  (H B.x0 B.y0 + H B.x0 B.y1 + H B.x1 B.y0 + H B.x1 B.y1) / 4

def residual (B : Rect) (H : Surface) (x y : Real) : Real :=
  H x y - rowPart B H x - colPart B H y

theorem fourPieces (B : Rect) (H : Surface) (x y : Real) :
    4 * residual B H x y =
    inc H B.x0 x B.y0 y - inc H x B.x1 B.y0 y -
    inc H B.x0 x y B.y1 + inc H x B.x1 y B.y1 := by
  unfold residual rowPart colPart inc
  ring

theorem fourPiecesSum (B : Rect) (H : Surface) (x y : Real) :
    full B H = inc H B.x0 x B.y0 y + inc H x B.x1 B.y0 y +
      inc H B.x0 x y B.y1 + inc H x B.x1 y B.y1 := by
  unfold full inc
  ring

theorem additiveInvariant (H : Surface) (r s : Real -> Real) (u v w z : Real) :
    inc (fun x y => H x y - r x - s y) u v w z = inc H u v w z := by
  unfold inc
  ring

def Uniform (B : Rect) (H : Surface) (r s : Real -> Real) (e : Real) : Prop :=
  forall x y, InX B x -> InY B y -> |H x y - r x - s y| <= e

theorem achieves (B : Rect) (H : Surface) (good : Super B H) :
    Uniform B H (rowPart B H) (colPart B H) (full B H / 4) := by
  intro x y hx hy
  change |residual B H x y| <= full B H / 4
  have ll := good B.x0 x B.y0 y le_rfl hx.1 hx.2 le_rfl hy.1 hy.2
  have lr := good x B.x1 B.y0 y hx.1 hx.2 le_rfl le_rfl hy.1 hy.2
  have ul := good B.x0 x y B.y1 le_rfl hx.1 hx.2 hy.1 hy.2 le_rfl
  have ur := good x B.x1 y B.y1 hx.1 hx.2 le_rfl hy.1 hy.2 le_rfl
  have sum4 := fourPiecesSum B H x y
  have alt4 := fourPieces B H x y
  apply abs_le.mpr
  constructor <;> linarith only [sum4, alt4, ll, lr, ul, ur]

theorem cornerValues (B : Rect) (H : Surface) :
    residual B H B.x0 B.y0 = full B H / 4 /\
    residual B H B.x1 B.y0 = -(full B H / 4) /\
    residual B H B.x0 B.y1 = -(full B H / 4) /\
    residual B H B.x1 B.y1 = full B H / 4 := by
  unfold residual rowPart colPart full inc
  constructor
  case left => ring
  constructor
  case left => ring
  constructor <;> ring

theorem lowerBound (B : Rect) (H : Surface) (r s : Real -> Real) (e : Real)
    (fits : Uniform B H r s e) : |full B H| / 4 <= e := by
  have x0 : InX B B.x0 := And.intro le_rfl B.orderedX
  have x1 : InX B B.x1 := And.intro B.orderedX le_rfl
  have y0 : InY B B.y0 := And.intro le_rfl B.orderedY
  have y1 : InY B B.y1 := And.intro B.orderedY le_rfl
  have a := abs_le.mp (fits _ _ x0 y0)
  have b := abs_le.mp (fits _ _ x0 y1)
  have c := abs_le.mp (fits _ _ x1 y0)
  have d := abs_le.mp (fits _ _ x1 y1)
  have bound : |full B H| <= 4 * e := by
    unfold full inc
    apply abs_le.mpr
    constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
  linarith only [bound]

def feasible (B : Rect) (H : Surface) : Set Real :=
  fun e => Exists fun r : Real -> Real => Exists fun s : Real -> Real => Uniform B H r s e

theorem minimax (B : Rect) (H : Surface) (good : Super B H) :
    IsLeast (feasible B H) (full B H / 4) := by
  constructor
  case left =>
    exact Exists.intro (rowPart B H) (Exists.intro (colPart B H) (achieves B H good))
  case right =>
    intro e he
    obtain raw := good B.x0 B.x1 B.y0 B.y1 le_rfl B.orderedX le_rfl le_rfl B.orderedY le_rfl
    have hfull : 0 <= full B H := raw
    apply Exists.elim he
    intro r hs
    apply Exists.elim hs
    intro s ok
    simpa only [abs_of_nonneg hfull] using lowerBound B H r s e ok

theorem minimaxValue (B : Rect) (H : Surface) (good : Super B H) :
    sInf (feasible B H) = full B H / 4 := (minimax B H good).csInf_eq

def flux (k x y : Real) := k*x-y^2
def logFlux (k : Real) : Surface := fun x y => Real.log |flux k x y|

def OneSign (B : Rect) (k : Real) : Prop :=
  (forall x y, InX B x -> InY B y -> 0 < flux k x y) \/
  (forall x y, InX B x -> InY B y -> flux k x y < 0)

theorem fluxCross (k u v w z : Real) :
    flux k u w * flux k v z - flux k u z * flux k v w =
    k*(v-u)*(z-w)*(z+w) := by
  unfold flux
  ring

private theorem logFromProducts (a b c d : Real) (hb : 0 < b*c) (ha : 0 < a*d)
    (h : b*c <= a*d) :
    0 <= Real.log |a| - Real.log |b| - Real.log |c| + Real.log |d| := by
  have nz1 : Ne (b*c) 0 := ne_of_gt hb
  have nz2 : Ne (a*d) 0 := ne_of_gt ha
  have nb := (mul_ne_zero_iff.mp nz1).1
  have nc := (mul_ne_zero_iff.mp nz1).2
  have na := (mul_ne_zero_iff.mp nz2).1
  have nd := (mul_ne_zero_iff.mp nz2).2
  have lh := Real.log_le_log hb h
  rw [Real.log_mul nb nc, Real.log_mul na nd] at lh
  simp only [Real.log_abs]
  linarith only [lh]

theorem fluxSuper (B : Rect) (k : Real) (hk : 0 <= k) (hy : 0 <= B.y0)
    (hs : OneSign B k) : Super B (logFlux k) := by
  intro u v w z hu huv hv hw hwz hz
  have ux : InX B u := And.intro hu (huv.trans hv)
  have vx : InX B v := And.intro (hu.trans huv) hv
  have wy : InY B w := And.intro hw (hwz.trans hz)
  have zy : InY B z := And.intro (hw.trans hwz) hz
  have hcross := fluxCross k u v w z
  have wp : 0 <= w := hy.trans hw
  have zp : 0 <= z := wp.trans hwz
  have pos := mul_nonneg (mul_nonneg (mul_nonneg hk (sub_nonneg.mpr huv))
    (sub_nonneg.mpr hwz)) (add_nonneg zp wp)
  have compare : flux k u z * flux k v w <= flux k u w * flux k v z := by
    linarith only [hcross, pos]
  unfold inc logFlux
  cases hs with
  | inl hp =>
    exact logFromProducts _ _ _ _ (mul_pos (hp _ _ ux zy) (hp _ _ vx wy))
      (mul_pos (hp _ _ ux wy) (hp _ _ vx zy)) compare
  | inr hn =>
    exact logFromProducts _ _ _ _ (mul_pos_of_neg_of_neg (hn _ _ ux zy) (hn _ _ vx wy))
      (mul_pos_of_neg_of_neg (hn _ _ ux wy) (hn _ _ vx zy)) compare

theorem fluxMinimax (B : Rect) (k : Real) (hk : 0 <= k) (hy : 0 <= B.y0)
    (hs : OneSign B k) : IsLeast (feasible B (logFlux k)) (full B (logFlux k) / 4) :=
  minimax B _ (fluxSuper B k hk hy hs)

private def unitSquare : Rect :=
  { x0 := 0, x1 := 1, y0 := 0, y1 := 1,
    orderedX := by norm_num, orderedY := by norm_num }

theorem oneFifthImpossible : Not (feasible unitSquare (fun x y => x*y) (1/5)) := by
  intro h
  apply Exists.elim h
  intro r hs
  apply Exists.elim hs
  intro s ok
  have hl := lowerBound unitSquare (fun x y => x*y) r s (1/5) ok
  norm_num [full, inc, unitSquare] at hl

theorem negativeStateExample : inc (logFlux 1) 8 9 (-2) (-1) < 0 := by
  have cmp := Real.log_lt_log (by norm_num : (0:Real) < 4*8)
    (by norm_num : (4:Real)*8 < 7*5)
  rw [Real.log_mul (by norm_num : Ne (4:Real) 0) (by norm_num : Ne (8:Real) 0),
      Real.log_mul (by norm_num : Ne (7:Real) 0) (by norm_num : Ne (5:Real) 0)] at cmp
  unfold inc logFlux flux
  norm_num
  linarith only [cmp]

end
end BalancedRectangle

#print axioms BalancedRectangle.minimax
#print axioms BalancedRectangle.lowerBound
#print axioms BalancedRectangle.cornerValues
#print axioms BalancedRectangle.minimaxValue
#print axioms BalancedRectangle.fluxMinimax
#print axioms BalancedRectangle.oneFifthImpossible
#print axioms BalancedRectangle.negativeStateExample
