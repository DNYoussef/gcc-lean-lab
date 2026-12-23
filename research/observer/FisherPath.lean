import Sufficiency
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
noncomputable section
namespace Observer.FisherPath
open Translation FlagFisher ModularGap
variable {X Y : Type} [Fintype X] [Fintype Y]

def push (K : X -> Law Y) (d : X -> Real) (y : Y) :=
  Finset.univ.sum fun x => d x * (K x).mass y

def cost (p : Law X) (K : X -> Law Y) (d : X -> Real) (y : Y) (x : X) :=
  p.mass x * (K x).mass y *
    (d x / p.mass x - push K d y / (send p K).mass y)^2

/-- The Fisher loss is a sum of squared score differences on channel edges. -/
theorem score_loss (p : Law X) (K : X -> Law Y) (d : X -> Real)
    (hp : forall x, 0 < p.mass x) (hq : forall y, 0 < (send p K).mass y) :
    (Finset.univ.sum fun y => Finset.univ.sum (cost p K d y)) =
      fisher p.mass d - fisher (send p K).mass (push K d) := by
  have col (y : Y) : Finset.univ.sum (cost p K d y) =
      (Finset.univ.sum fun x => d x ^ 2 / p.mass x * (K x).mass y) -
        push K d y ^ 2 / (send p K).mass y := by
    have hy := hq y
    have atom (x : X) : cost p K d y x =
        d x ^ 2 / p.mass x * (K x).mass y -
        (2 * push K d y / (send p K).mass y) * (d x * (K x).mass y) +
        (push K d y / (send p K).mass y)^2 * (p.mass x * (K x).mass y) := by
      have hx := hp x
      unfold cost
      field_simp
      ring
    rw [Finset.sum_congr rfl (fun x _ => atom x), Finset.sum_add_distrib,
        Finset.sum_sub_distrib, <- Finset.mul_sum, <- Finset.mul_sum]
    generalize (Finset.univ.sum fun x => d x ^ 2 / p.mass x * (K x).mass y) = a
    change a - _ * push K d y + _ * (send p K).mass y = _
    field_simp
    ring
  simp_rw [col]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [<- Finset.mul_sum, Law.total, mul_one]
  rfl

variable (P : Real -> Law X) (K : X -> Law Y) (d : Real -> X -> Real)
    (I : Set Real) (hI : Convex Real I)
    (hp : forall t, Membership.mem I t -> forall x, 0 < (P t).mass x)
    (hq : forall t, Membership.mem I t -> forall y, 0 < (send (P t) K).mass y)
    (hd : forall t, Membership.mem I t -> forall x, HasDerivAt (fun u => (P u).mass x) (d t x) t)
    (he : forall t, Membership.mem I t -> fisher (P t).mass (d t) =
      fisher (send (P t) K).mass (push K (d t)))

include hI hp hq hd he in
/-- Each posterior coordinate has zero derivative, so it is constant on the interval. -/
theorem posterior_constant (a b : Real) (ha : Membership.mem I a) (hb : Membership.mem I b) (y : Y) (x : X) :
    (reverse (P b) K (hq b hb) y).mass x = (reverse (P a) K (hq a ha) y).mass x := by
  let f := fun t => (P t).mass x * (K x).mass y / (send (P t) K).mass y
  have zero (t : Real) (ht : Membership.mem I t) : HasDerivAt f 0 t := by
    have pos (j : Y) (i : X) : 0 <= cost (P t) K (d t) j i :=
      mul_nonneg (mul_nonneg ((P t).pos i) ((K i).pos j)) (sq_nonneg _)
    have z := score_loss (P t) K (d t) (hp t ht) (hq t ht)
    rw [he t ht, sub_self] at z
    have col := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg (fun i _ => pos j i))).mp z y (Finset.mem_univ y)
    have atom := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => pos y i)).mp col x (Finset.mem_univ x)
    have slope : HasDerivAt (fun u => (send (P u) K).mass y) (push K (d t) y) t := by
      exact HasDerivAt.fun_sum (A := fun i u => (P u).mass i * (K i).mass y)
        (A' := fun i => d t i * (K i).mass y) (u := Finset.univ)
        fun i _ => (hd t ht i).mul_const _
    have h := ((hd t ht x).mul_const ((K x).mass y)).fun_div slope (hq t ht y).ne'
    apply h.congr_deriv
    apply div_eq_zero_iff.mpr
    left
    by_cases hk : (K x).mass y = 0
    . simp [hk]
    have eq := (mul_eq_zero.mp atom).resolve_left
      (mul_ne_zero (hp t ht x).ne' hk)
    have e := (div_eq_div_iff (hp t ht x).ne' (hq t ht y).ne').mp
      (sub_eq_zero.mp (sq_eq_zero_iff.mp eq))
    linear_combination (K x).mass y * e
  have bound := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun _ => 0) (C := 0)
    (fun t ht => (zero t ht).hasDerivWithinAt) (by simp) ha hb
  simpa [f, reverse, sub_eq_zero] using bound

include hI hp hq hd he in
/-- A single Bayes reverse fixed at any reference a restores the whole path. -/
theorem global_recovery (a : Real) (ha : Membership.mem I a) (b : Real) (hb : Membership.mem I b) :
    send (send (P b) K) (reverse (P a) K (hq a ha)) = P b := by
  have eq : (send (send (P b) K) (reverse (P a) K (hq a ha))).mass = (P b).mass := by
    funext x
    change (Finset.univ.sum fun y => (send (P b) K).mass y *
      (reverse (P a) K (hq a ha) y).mass x) = _
    have term (y : Y) : (send (P b) K).mass y * (reverse (P a) K (hq a ha) y).mass x =
        (P b).mass x * (K x).mass y := by
      rw [<- posterior_constant P K d I hI hp hq hd he a b ha hb y x]
      change (send (P b) K).mass y * (_ / (send (P b) K).mass y) = _
      have hy := hq b hb y
      field_simp
    simp_rw [term, <- Finset.mul_sum, Law.total, mul_one]
  revert eq
  generalize send (send (P b) K) (reverse (P a) K (hq a ha)) = q
  generalize P b = p
  cases q
  cases p
  simp

/-- At a fixed law the merge preserves a change in total mass of the pair,
but erases a change in the split within the pair. -/
theorem merge_control :
    let p : Fin 3 -> Real := ![1/2, 1/6, 1/3]
    let q : Bool -> Real := fun _ => 1/2
    let v : Fin 3 -> Real := ![-1, 1/3, 2/3]
    let w : Fin 3 -> Real := ![0, 1, -1]
    fisher p v = 4 /\ fisher q (push Sufficiency.merge v) = 4 /\
      fisher p w = 9 /\ fisher q (push Sufficiency.merge w) = 0 := by
  norm_num [fisher, push, Sufficiency.merge, binaryLaw, lo, hi, Fin.sum_univ_succ]

end Observer.FisherPath
