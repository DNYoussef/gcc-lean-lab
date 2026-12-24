import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Carse.Reading
import Carse.Coalitions

namespace Carse.Coalitions

-- The observer receives only the two proposed yes/no checks.
def endpoints (rho : Rat) := (netGain 1 rho < 0, netGain 4 rho < 0)
def passes (rho : Rat) := forall k : Nat, 1 <= k -> k <= 4 -> netGain k rho < 0

-- Multiply by the positive total contest weight. This version accepts arbitrary
-- weights (including nonquadratic contest designs) and avoids roots.
theorem reserveTest (w d h win loss baseline : Rat) (pos : 0 < w + d) :
    let P := h*w/(w+d)
    P*win - (1-P)*loss < baseline <->
    w*(h*(win+loss)-(baseline+loss)) < d*(baseline+loss) := by
  dsimp
  field_simp
  constructor <;> intro a <;> linarith

-- Connect the weight comparison to the quadratic contest on its natural domain.
theorem quadraticTest (N k : Nat) (hk : 0 < k) (_hN : k <= N)
    (alpha rho p q f s b loss : Rat) :
    let w := (k : Rat)^2
    let d := (alpha*((N : Rat)-k)+rho)^2
    let baseline := stay N f b
    deviation k (success N k alpha rho p q) s b loss < baseline <->
    w*((1-p*q)*(1/(k : Rat)+s*b+loss)-(baseline+loss)) < d*(baseline+loss) := by
  have pos : 0 < (k : Rat) := by exact_mod_cast hk
  unfold stay deviation success
  exact reserveTest ((k : Rat)^2) ((alpha*((N : Rat)-k)+rho)^2) (1-p*q)
    (1/(k : Rat)+s*b) loss ((1-f)/N+b) (by positivity)

-- In the opening case, the two close-by reserves fall on opposite sides.
theorem crossing :
    0 < netGain 3 (6606/10000) /\ netGain 3 (6607/10000) < 0 := by decide +kernel

-- For this family only, test one size instead of four. A reserve of 3/5
-- separates the three easy comparisons from the binding one.
theorem oneQuestion (rho : Rat) (nonneg : 0 <= rho) :
    passes rho <-> netGain 3 rho < 0 := by
  constructor
  . exact fun all => all 3 (by decide) (by decide)
  intro three
  have large : 3/5 < rho := by
    by_contra! small
    norm_num [netGain, deviation, success, stay] at three
    have pos : 0 < 9 + (1+rho)^2 := by positivity
    field_simp at three
    nlinarith
  intro k lo hi
  have casesK : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 := by omega
  rcases casesK with h | h | h | h <;> subst k
  . norm_num [netGain, deviation, success, stay]
    field_simp
    nlinarith
  . norm_num [netGain, deviation, success, stay]
    field_simp
    nlinarith
  . exact three
  . norm_num [netGain, deviation, success, stay]
    field_simp
    nlinarith

theorem sharpBoundary (rho : Rat) (nonneg : 0 <= rho) :
    passes rho <-> 5571/2020 < (1+rho)^2 := by
  rw [oneQuestion rho nonneg]
  norm_num [netGain, deviation, success, stay]
  have pos : 0 < 9 + (1+rho)^2 := by positivity
  field_simp
  constructor <;> intro h <;> linarith

-- Even recording every other size misses the change at size three.
theorem otherSizesInsufficient :
    Not (Determines (fun r => (endpoints r, netGain 2 r < 0)) passes) := by
  apply lostDistinction (x := 1/2) (y := 1)
  . apply Prod.ext
    . apply Prod.ext
      . exact propext (iff_of_true hiddenCoalition.1 (allSizesDeterred 1 (by decide) (by decide)).1)
      . exact propext (iff_of_true hiddenCoalition.2.2.2.2 (allSizesDeterred 4 (by decide) (by decide)).1)
    . exact propext (iff_of_true hiddenCoalition.2.1 (allSizesDeterred 2 (by decide) (by decide)).1)
  . intro h
    have good : passes 1 := fun k lo hi => (allSizesDeterred k lo hi).1
    rw [<- h] at good
    have gain := hiddenCoalition.2.2.2.1
    have loss := good 3 (by decide) (by decide)
    grind

end Carse.Coalitions
