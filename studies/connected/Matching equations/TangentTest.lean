import GKRelatives.AD
import GrossmanKatz.Tangent

/- A finite comparison in log input and log output coordinates.
   Exact base point and slope. One noisy query, shared by both lines. -/
namespace TangentTest
open GK GK.AD
noncomputable section

def tree : Expr Unit := Expr.times (Expr.var ()) (Expr.var ())

def curve := Expr.generated geometric geometric tree

def slope (t : Real) := (Expr.forward geometric geometric tree (geometric t)).2

theorem log_curve (x : GK.Pos) : (curve x).val = Real.exp ((Real.log x.val)^2) := by
  simp only [curve, Expr.generated, GK.lift, tree, Expr.eval, geometric_symm, geometric_apply, sq]

/-- The lab's forward pass really supplies the tangent in this chart. -/
theorem certified (t : Real) : TangentSlope geometric geometric curve (slope t) (geometric t) :=
  hasD_iff_tangent.mp (tree.forward_hasD geometric geometric (geometric t) (And.intro trivial trivial))

/-- The rival adds g to the decoded AD slope. The query moves by h in log input. -/
def error (t h g noise : Real) : Real :=
  abs (coord geometric geometric curve (t+h) + noise -
    geometric.symm (through geometric geometric (geometric t) (curve (geometric t))
      (geometric (geometric.symm (slope t) + g)) (geometric (t+h))))

theorem error_eq (t h g noise : Real) : error t h g noise = abs (h^2 + noise - g*h) := by
  have s : slope t = geometric (2*t) := by
    change geometric (tree.jvp (fun _ => geometric.symm (geometric t)) (fun _ => 1)) = _
    simp only [Equiv.symm_apply_apply]
    simp [tree, Expr.eval, two_mul]
  unfold error
  rw [s]
  simp only [coord, curve, Expr.generated, GK.lift, through, tree, Expr.eval,
    Equiv.symm_apply_apply]
  congr 1
  ring

def Wins (t h g e : Real) : Prop :=
  forall noise : Real, abs noise <= e -> error t h 0 noise < error t h g noise

variable (t : Real) {g h e : Real}

/-- Necessary and sufficient margin at any given positive step. -/
theorem step_iff (hg : 0 < g) (hh : 0 < h) (he : 0 <= e) :
    Wins t h g e <-> h^2 + e < g*h/2 := by
  have pos := mul_pos hg hh
  simp only [Wins, error_eq, zero_mul, sub_zero, <- sq_lt_sq]
  constructor
  . intro win
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [win e (abs_of_nonneg he).le]
  intro margin noise hn
  have lt : h^2 + noise < g*h/2 := by linarith only [margin, (abs_le.mp hn).2]
  linarith only [mul_lt_mul_of_pos_left lt pos]

/-- The best step is a quarter of the slope gap. -/
theorem quarter_iff (hg : 0 < g) (he : 0 <= e) :
    Wins t (g/4) g e <-> e < g^2/16 := by
  rw [step_iff t hg (by linarith) he]
  constructor <;> intro h <;> linarith

theorem possible_iff (hg : 0 < g) (he : 0 <= e) :
    (Exists fun h : Real => And (0 < h) (Wins t h g e)) <-> e < g^2/16 := by
  constructor
  . intro witness
    refine witness.elim fun h hyp => ?_
    linarith only [(step_iff t hg hyp.1 he).mp hyp.2, sq_nonneg (h-g/4)]
  intro good
  exact Exists.intro (g/4) (And.intro (by linarith) ((quarter_iff t hg he).mpr good))

/-- At the threshold the upper noise endpoint produces a tie. -/
theorem threshold_tie (g : Real) :
    error t (g/4) 0 (g^2/16) = error t (g/4) g (g^2/16) := by
  rw [error_eq, error_eq, <- abs_neg ( _ - g * (g/4))]
  congr 1
  ring

/-- A rival allowed to pick its slope after the step fits the clean query exactly. -/
theorem adaptive_secant (hh : 0 < h) :
    And (error t h h 0 = 0) (0 < error t h 0 0) := by
  rw [error_eq, error_eq]
  simp [sq, mul_pos hh hh]

#print axioms log_curve
#print axioms certified
#print axioms error_eq
#print axioms step_iff
#print axioms quarter_iff
#print axioms possible_iff
#print axioms threshold_tie
#print axioms adaptive_secant
end
end TangentTest

