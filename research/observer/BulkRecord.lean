import ModularGap

/-! A finite commuting model for JLMS, Eqs. 2.7 and 3.8-3.10.
The boundary record consists of the bulk sector and an edge label.
The entropy of the edge law in each sector models the area operator. -/
set_option autoImplicit false
noncomputable section
namespace Observer.BulkRecord
open Translation ModularGap

variable {X Y : Type} [Fintype X] [Fintype Y]
variable (p q : Law X) (K L : X -> Law Y)

def area := Finset.univ.sum fun x => p.mass x * entropy (K x)

/-- Only occupied sectors impose support requirements on the edge laws. -/
def compatible := forall x, 0 < p.mass x -> supported (K x) (L x)

theorem support (h : supported p q) (g : compatible p K L) :
    supported (joint p K) (joint q L) := by
  intro i hi
  change 0 < p.mass i.1 * (K i.1).mass i.2 at hi
  have u := pos_of_mul_pos_right hi (p.pos i.1)
  have v := pos_of_mul_pos_left hi u.le
  exact mul_pos (h _ v) (g _ v _ u)

/-- The boundary energy splits into the bulk and a conditional cross entropy. -/
theorem energy_split (h : supported p q) (g : compatible p K L) :
    energy (joint p K) (joint q L) = energy p q +
      Finset.univ.sum fun x => p.mass x * energy (K x) (L x) := by
  unfold energy
  rw [Fintype.sum_prod_type, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have a : -p.mass x * Real.log (q.mass x) =
      Finset.univ.sum fun y => -p.mass x * Real.log (q.mass x) * (K x).mass y := by
    rw [<- Finset.mul_sum, Law.total, mul_one]
  rw [a, Finset.mul_sum, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp only [joint]
  rcases (p.pos x).eq_or_lt with z|u
  . rw [<- z]; ring
  rcases ((K x).pos y).eq_or_lt with z|v
  . rw [<- z]; ring
  rw [Real.log_mul (h x u).ne' (g x u y v).ne']
  ring

theorem entropy_area : entropy (joint p K) = entropy p + area p K := by
  exact energy_split p p K K (fun _ a => a) (fun _ _ _ b => b)

theorem energy_area (h : supported p q) :
    energy (joint p K) (joint q K) = energy p q + area p K := by
  exact energy_split p q K K h (fun _ _ _ b => b)

theorem cancel (h : supported p q) : rel (joint p K) (joint q K) = rel p q := by
  rw [<- casini, <- casini p q, energy_area p q K h,
    energy_area q q K (fun _ a => a), entropy_area, entropy_area]
  ring

/-- Changing edge laws contributes exactly the mean conditional divergence. -/
theorem defect (h : supported p q) (g : compatible p K L) :
    rel (joint p K) (joint q L) - rel p q =
      Finset.univ.sum fun x => p.mass x * rel (K x) (L x) := by
  have diff {Z : Type} [Fintype Z] (a b : Law Z) : rel a b = energy a b - entropy a := by
    rw [<- casini, show energy b b = entropy b by rfl]
    ring
  rw [diff, diff p q, energy_split p q K L h g, entropy_area]
  simp_rw [diff, mul_sub, Finset.sum_sub_distrib]
  unfold area
  ring

/-- Reattach the reference edge law after retaining just the bulk sector.
One reconstruction controls every randomized binary decision. -/
theorem edge_test (h : supported p q) (g : compatible p K L)
    (f : Prod X Y -> DualReading.Prob) :
    (mean (joint p K) f - mean (joint p L) f)^2 <=
      rel (joint p K) (joint q L) - rel p q := by
  have hs : supported p p := fun _ a => a
  have eq := (defect p q K L h g).trans (defect p p K L hs g).symm
  rw [eq, show rel p p = 0 by simp [rel], sub_zero]
  exact test _ _ (support p p K L hs g) f

/-- Equality requires precisely the same conditionals on occupied sectors. -/
theorem cancel_iff (h : supported p q) (g : compatible p K L) :
    rel (joint p K) (joint q L) = rel p q <->
      forall x, 0 < p.mass x -> forall y, (K x).mass y = (L x).mass y := by
  constructor
  . intro eq x hx y
    classical
    let f : Prod X Y -> DualReading.Prob := fun i =>
      if i = (x,y) then Translation.hi else Translation.lo
    have point (M : X -> Law Y) : mean (joint p M) f = p.mass x * (M x).mass y := by
      simp [mean, f, joint, Translation.lo, Translation.hi, apply_ite Subtype.val]
    have t := edge_test p q K L h g f
    rw [eq, sub_self, point, point] at t
    have w := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm t (sq_nonneg _)))
    exact (mul_eq_mul_left_iff.mp w).resolve_right hx.ne'
  intro a
  apply sub_eq_zero.mp
  rw [defect p q K L h g]
  apply Finset.sum_eq_zero
  intro x _
  rcases (p.pos x).eq_or_lt with z|u
  . rw [<- z, zero_mul]
  simp [rel, a x u]

/-- The area can change even when relative entropy is preserved.
Switching the reference edge in one sector then adds a positive defect. -/
theorem example_pair :
    let u := binaryLaw (Subtype.mk (1/2) (by norm_num))
    let v := binaryLaw (Subtype.mk (3/4) (by norm_num))
    let K : Bool -> Law Bool := fun x => if x then u else binaryLaw Translation.lo
    let L : Bool -> Law Bool := fun _ => u
    area v K - area u K = Real.log 2 / 4 /\
    rel (joint v K) (joint u K) = rel v u /\
    rel (joint v K) (joint u L) - rel v u = Real.log 2 / 4 := by
  intro u v K L
  have h : supported v u := by
    intro x _
    cases x <;> norm_num [u, binaryLaw]
  have g : compatible v K L := by
    intro _ _ y _
    cases y <;> norm_num [L, u, binaryLaw]
  rw [cancel v u K h, defect v u K L h g]
  norm_num [area, entropy, rel, Bridge.Entropy.eta, K, L, u, v, binaryLaw,
    Translation.lo, Real.log_div]
  constructor <;> ring

end Observer.BulkRecord
