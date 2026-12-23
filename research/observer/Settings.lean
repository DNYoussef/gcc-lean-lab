import Born
import Mathlib.Tactic.LinearCombination
import Synergetics.Gyrovector

/-! The controls lie in the open gyro disk. The available settings are
an unknown subset of the plane. A unit seed, an upper bound on one
coordinate, phase closure and fair-coin closure determine that subset. -/
set_option autoImplicit false
noncomputable section
namespace QuantumInfo.Born
open Synergetics.Gyro ComplexConjugate

/-- Every unit phase apart from -1 can be produced by a single gyration. -/
theorem single_phase (u : Complex) (hu : Complex.normSq u = 1) (hne : Ne u (-1)) :
    Exists fun x : Disk => Exists fun y : Disk => phase x y = u := by
  let w := (u-1)/2
  have hw : Complex.normSq w < 1 := by
    have h := Complex.normSq_pos.mpr (show Ne (u+1) 0 by
      exact fun e => hne (eq_neg_of_add_eq_zero_left e))
    rw [Complex.normSq_add,hu] at h
    unfold w
    rw [Complex.normSq_div,Complex.normSq_sub,hu]
    norm_num [Complex.normSq_apply] at h
    norm_num [Complex.normSq_apply]
    linarith
  let r := (1+Complex.normSq w)/2
  have hr : 0 < r := by unfold r; linarith [Complex.normSq_nonneg w]
  have hr' : r < 1 := by unfold r; linarith
  have a : Complex.normSq (w/(r : Complex)) < 1 := by
    rw [Complex.normSq_div,Complex.normSq_ofReal,div_lt_one (mul_pos hr hr)]
    unfold r
    nlinarith [sq_pos_of_pos (sub_pos.mpr hw)]
  have b : Complex.normSq (r : Complex) < 1 := by
    rw [Complex.normSq_ofReal]
    nlinarith
  let x : Disk := Subtype.mk _ a
  let y : Disk := Subtype.mk _ b
  refine Exists.intro x (Exists.intro y ?_)
  have deneq : den y x = 1+w := by
    change 1 + conj (r : Complex) * (w/(r : Complex)) = 1+w
    rw [Complex.conj_ofReal]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  rw [phase,div_eq_iff (den_ne _ _),<- conjugate_den y x,deneq]
  have h : u * conj u = 1 := by rw [Complex.mul_conj, hu, Complex.ofReal_one]
  have two : conj (2 : Complex) = 2 := by
    rw [show (2 : Complex) = 1+1 by ring, map_add, map_one]
  unfold w
  simp [two]
  linear_combination (-1/2)*h

structure Available (S : Complex -> Prop) : Prop where
  seed : S 1
  limit : forall z, S z -> z.re <= 1
  turn : forall (x y : Disk) z, S z -> S (phase x y * z)
  mix : forall z w, S z -> S w -> S ((z+w)/2)

theorem rotations {S : Complex -> Prop} (h : Available S)
    (u z : Complex) (hu : Complex.normSq u = 1) (hz : S z) : S (u*z) := by
  have step (a b : Complex) (ha : Complex.normSq a = 1)
      (ne : Ne a (-1)) (hb : S b) : S (a*b) := by
    cases single_phase a ha ne
    rename_i x hx
    cases hx
    rename_i y hy
    rw [<- hy]
    exact h.turn x y b hb
  by_cases e : u = -1
  . have quarter (b : Complex) (hb : S b) : S (Complex.I*b) :=
      step _ _ (by simp) (by
        intro eq
        have f := congrArg Complex.im eq
        norm_num at f) hb
    have k := quarter _ (quarter z hz)
    rwa [<- mul_assoc,Complex.I_mul_I,<- e] at k
  exact step u z hu e hz

theorem settings {S : Complex -> Prop} (h : Available S) (z : Complex) :
    S z <-> Complex.normSq z <= 1 := by
  constructor
  . intro hz
    by_cases zero : z = 0
    . simp [zero]
    let r := Norm.norm z
    have hr : 0 < r := norm_pos_iff.mpr zero
    have sq : r*r = Complex.normSq z := by rw [<- pow_two]; exact Complex.sq_norm _
    have unit : Complex.normSq (conj z/(r : Complex)) = 1 := by
      rw [Complex.normSq_div,Complex.normSq_conj,Complex.normSq_ofReal,<- sq]
      exact div_self (mul_pos hr hr).ne'
    have rot := rotations h _ z unit hz
    have eq : conj z / (r : Complex) * z = (r : Complex) := by
      rw [div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,<- sq,Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    rw [eq] at rot
    have bound : r <= 1 := h.limit _ rot
    rw [<- sq]
    nlinarith
  intro d
  have unit (a : Complex) (ha : Complex.normSq a = 1) : S a := by
    simpa using rotations h a 1 ha h.seed
  by_cases zero : z = 0
  . simpa [zero] using h.mix 1 (-1) h.seed (unit _ (by simp))
  let t := Real.sqrt ((1-Complex.normSq z)/Complex.normSq z)
  have sq : t^2*Complex.normSq z = 1-Complex.normSq z := by
    have pos := Complex.normSq_pos.mpr zero
    unfold t
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr d) pos.le)]
    field_simp
  have circle (s : Real) (e : s^2 = t^2) :
      S (((1 : Real) + s * Complex.I)*z) := by
    apply unit
    rw [Complex.normSq_mul,Complex.normSq_add_mul_I,e]
    linarith
  have m := h.mix _ _ (circle t rfl) (circle (-t) (by ring))
  convert m using 1
  push_cast
  ring

theorem setting_disk {S : Complex -> Prop} (h : Available S) (x z : Real) :
    S (x + z*Complex.I) <-> disk x z := by
  rw [settings h,Complex.normSq_add_mul_I]
  rfl

/-- The operational assumptions have a concrete model. -/
theorem disk_available : Available (fun z => Complex.normSq z <= 1) := by
  constructor
  . norm_num
  . intro z h
    rw [Complex.normSq_apply] at h
    nlinarith [sq_nonneg z.im]
  . intro x y z h
    rw [Complex.normSq_mul, phase_unit, one_mul]
    exact h
  intro z w hz hw
  rw [Complex.normSq_div,Complex.normSq_add]
  have h := Complex.normSq_nonneg (z-w)
  rw [Complex.normSq_sub] at h
  rw [show Complex.normSq 2 = 4 by norm_num [Complex.normSq_apply]]
  linarith

end QuantumInfo.Born
