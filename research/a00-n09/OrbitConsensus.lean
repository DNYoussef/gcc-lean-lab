import Synergetics.KissingDesign
import Synergetics.KissingEquality

/- Averaging against invariant features of a four-step action.
   The actual E8 kernels need not be projections. -/
open Synergetics.RationalTrig.Kissing
open Finset
open scoped Classical
noncomputable section
namespace OrbitConsensus
set_option autoImplicit false

variable {I : Type} (T : Equiv.Perm I)

def avg (f : I -> Real) (i : I) : Real :=
  (f i + f (T (T i)) + (f (T i) + f (T (T (T i))))) / 4

variable (h4 : forall i, T (T (T (T i))) = i)

include h4 in
theorem invariant (f : I -> Real) (i : I) : avg T f (T i) = avg T f i := by
  simp only [avg, h4]
  ring

theorem fixed (f : I -> Real) (hf : forall i, f (T i) = f i) : avg T f = f := by
  funext i
  simp only [avg, hf]
  ring

variable [Fintype I]

include h4 in
theorem adjoint (f g : I -> Real) :
    Finset.sum univ (fun i => avg T f i * g i) = Finset.sum univ (fun i => f i * avg T g i) := by
  have shift (a b : I -> Real) :
      Finset.sum univ (fun i => a (T i) * b i) =
        Finset.sum univ (fun i => a i * b (T (T (T i)))) := by
    simpa only [h4] using Equiv.sum_comp T (fun i => a i * b (T (T (T i))))
  have s2 := shift (fun i => f (T i)) g
  rw [shift f (fun i => g (T (T (T i))))] at s2
  simp only [h4] at s2
  have s3 : Finset.sum univ (fun i => f (T (T (T i))) * g i) =
      Finset.sum univ (fun i => f i * g (T i)) := by
    simpa only [mul_comm] using (shift g f).symm
  simp only [avg, div_mul_eq_mul_div, <- mul_div_assoc, add_mul, mul_add,
    sum_add_distrib, <- sum_div, s2, s3, shift f g]
  ring

include h4 in
theorem criterion (r : I -> Real) :
    Iff (forall i, avg T r i = 1)
      (forall f : I -> Real, (forall i, f (T i) = f i) ->
        Finset.sum univ (fun i => r i * f i) = Finset.sum univ f) := by
  constructor
  case mp =>
    intro h f hf
    have e := adjoint T h4 r f
    rw [fixed T f hf] at e
    simpa only [h, one_mul] using e.symm
  case mpr =>
    intro h j
    let g : I -> Real := fun i => if i = j then 1 else 0
    have e := h (avg T g) (invariant T h4 g)
    have ones := adjoint T h4 (fun _ => 1) g
    rw [fixed T (fun _ => 1) (fun _ => rfl)] at ones
    simp only [one_mul] at ones
    rw [<- adjoint T h4, <- ones] at e
    simpa [g] using e

abbrev Site := Fin 240
abbrev Code := Site -> Fin 8 -> Real

/-- Unnormalized first kernel of the two-stage problem, in real coefficients. -/
def M (p : Code) (U : Equiv.Perm Site) (i j : Site) : Real :=
  if dotProduct (p i) (p j) = 1/2 then 2 else
  if dotProduct (p i) (p j) = 0 then
    (if Or (p j = p (U i)) (p j = -p (U i)) then 2 else 1) else 0

def N (p : Code) (U : Equiv.Perm Site) (i j : Site) : Nat :=
  if And (dotProduct (p i) (p j) = 0) (dotProduct (p (U i)) (p j) = 0) then 1 else 0

private theorem quarter_orthogonal (p : Code) (U : Equiv.Perm Site)
    (turn : forall i, p (U (U i)) = -p i)
    (iso : forall i j, dotProduct (p (U i)) (p (U j)) = dotProduct (p i) (p j))
    (i : Site) : dotProduct (p i) (p (U i)) = 0 := by
  have h := iso (U i) i
  rw [turn, neg_dotProduct, dotProduct_comm (p (U i))] at h
  linarith

theorem row_total (p : Code) (U : Equiv.Perm Site)
    (unit : forall i, dotProduct (p i) (p i) = 1)
    (sep : forall i j, Not (i = j) -> dotProduct (p i) (p j) <= 1/2)
    (turn : forall i, p (U (U i)) = -p i)
    (iso : forall i j, dotProduct (p (U i)) (p (U j)) = dotProduct (p i) (p j))
    (i : Site) : univ.sum (N p U i) = 60 := by
  have ortho := quarter_orthogonal p U turn iso i
  have cnt := optimal_common p unit sep (by simp [Site]) i (U i)
  rw [ortho] at cnt
  norm_num at cnt
  unfold N
  rw [<- sum_filter, sum_const, smul_eq_mul, mul_one]
  change commonOrthogonal p i (U i) = 60
  exact_mod_cast cnt

/-- No assumption of transitivity or a particular coordinate realization. -/
theorem balanced (p : Code) (U : Equiv.Perm Site)
    (unit : forall i, dotProduct (p i) (p i) = 1)
    (sep : forall i j, Not (i = j) -> dotProduct (p i) (p j) <= 1/2)
    (turn : forall i, p (U (U i)) = -p i)
    (iso : forall i j, dotProduct (p (U i)) (p (U j)) = dotProduct (p i) (p j))
    (i k : Site) : avg U (M p U i) k = 1 := by
  let g := fun j l => dotProduct (p j) (p l)
  have step (j : Site) : g i (U j) = -g (U i) j := by
    have h := iso (U i) j
    rw [turn, neg_dotProduct] at h
    exact (neg_eq_iff_eq_neg.mp h)
  have ortho : g i (U i) = 0 := quarter_orthogonal p U turn iso i
  have eq (j l : Site) : Iff (g j l = 1) (p l = p j) := by
    constructor
    case mp =>
      intro h
      by_cases e : j = l
      case pos => rw [e]
      case neg =>
        have a : g j l <= 1/2 := sep j l e
        linarith
    case mpr => intro h; simp only [g, h, unit]
  let pole := fun t : Real => Or (t = 1) (t = -1)
  have pm (j l : Site) : Iff (pole (g j l)) (Or (p l = p j) (p l = -p j)) := by
    apply or_congr (eq j l)
    have h := eq (U (U j)) l
    simp only [g, turn, neg_dotProduct, neg_eq_iff_eq_neg] at h
    exact h
  have flip (t : Real) : Iff (pole (-t)) (pole t) := by
    simp [pole, neg_eq_iff_eq_neg, or_comm]
  have pair (j : Site) :
      M p U i j + M p U i (U (U j)) =
      2 - (if pole (g i j) then 2 else 0) + (if pole (g (U i) j) then 2 else 0) := by
    have ge (l : Site) : M p U i l =
        if g i l = 1/2 then 2 else if g i l = 0 then
        (if pole (g (U i) l) then 2 else 1) else 0 := by
      simp only [pm, g, M]
    have neg (l : Site) : g l (U (U j)) = -g l j := by simp only [g, turn, dotProduct_neg]
    simp only [ge, neg, flip]
    by_cases y : pole (g (U i) j)
    case pos =>
      have x : g i j = 0 := by
        rcases (pm _ _).mp y with h | h
        case inl => unfold g; rw [h]; exact ortho
        case inr => unfold g; rw [h, dotProduct_neg, neg_eq_zero]; exact ortho
      simp only [x, if_pos y]
      norm_num [pole]
    case neg =>
      simp only [if_neg y]
      by_cases d : i = j
      case pos =>
        have h : g i j = 1 := by rw [d]; exact unit _
        rw [h]; norm_num [pole]
      case neg =>
        have h := optimal_angles p unit sep (by simp [Site]) i j d
        change Or (g i j = -1) (Or (g i j = -1/2) (Or (g i j = 0) (g i j = 1/2))) at h
        rcases h with e | e | e | e <;> rw [e] <;> norm_num [pole]
  have rotate : g (U i) (U k) = g i k := iso i k
  rw [avg, pair k, pair (U k), step, rotate]
  simp only [flip]
  ring

/-- The final mean is exact even after any shared nonlinear feature map
    on the full second-kernel row. The feature need not be additive. -/
theorem nonlinear (p : Code) (U : Equiv.Perm Site)
    (unit : forall i, dotProduct (p i) (p i) = 1)
    (sep : forall i j, Not (i = j) -> dotProduct (p i) (p j) <= 1/2)
    (turn : forall i, p (U (U i)) = -p i)
    (iso : forall i j, dotProduct (p (U i)) (p (U j)) = dotProduct (p i) (p j))
    (feature : (Site -> Nat) -> Real) (i : Site) :
    Finset.sum univ (fun k => M p U i k * feature (N p U k)) =
      Finset.sum univ (fun k => feature (N p U k)) := by
  have h (k : Site) : U (U (U (U k))) = k := by
    by_contra bad
    have e := sep _ _ bad
    rw [turn, turn, neg_neg, unit] at e
    norm_num at e
  apply (criterion U h _).mp (balanced p U unit sep turn iso i)
  intro k
  apply congrArg feature
  funext j
  simp only [N, turn, neg_dotProduct, neg_eq_zero, and_comm]

end OrbitConsensus
#print axioms OrbitConsensus.criterion
#print axioms OrbitConsensus.nonlinear
