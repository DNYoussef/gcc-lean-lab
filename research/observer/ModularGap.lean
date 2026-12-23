import Translation
import Repricing

/-! Finite commuting Casini gap. A reference law is fixed, and
support hypotheses guard every operational use of a log ratio. -/
set_option autoImplicit false
noncomputable section
namespace Observer.ModularGap
open Translation DualReading Real Bridge
variable {X Y S : Type} [Fintype X] [Fintype Y]

def supported (p q : Law X) := forall x, 0 < p.mass x -> 0 < q.mass x

def entropy (p : Law X) := Finset.univ.sum fun x => Entropy.eta (p.mass x)
def energy (p q : Law X) := Finset.univ.sum fun x => -p.mass x * log (q.mass x)
def rel (p q : Law X) := Finset.univ.sum fun x =>
  p.mass x * (log (p.mass x) - log (q.mass x))

theorem casini (p q : Law X) :
    (energy p q - energy q q) - (entropy p - entropy q) = rel p q := by
  unfold energy entropy rel Entropy.eta
  rw [<- Finset.sum_sub_distrib, <- Finset.sum_sub_distrib, <- Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem residual (p q : Law X) (h : supported p q) :
    (Finset.univ.sum fun x => Entropy.residual (p.mass x) (q.mass x)) <= rel p q := by
  have point (x : X) : Entropy.residual (p.mass x) (q.mass x) <=
      (q.mass x - p.mass x) + p.mass x * (log (p.mass x)-log (q.mass x)) := by
    apply (Repricing.dominates (p.pos x) (q.pos x) (h x)).trans
    unfold Repricing.cost
    rcases (p.pos x).eq_or_lt with z|a
    . rw [<- z]; simp
    rw [log_div (h x a).ne' a.ne']
    exact le_of_eq (by ring)
  have k := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, q.total, p.total,
    sub_self, zero_add] at k
  exact k

theorem bound (p q : Law X) (h : supported p q) :
    entropy p - entropy q <= energy p q - energy q q := by
  apply sub_nonneg.mp
  rw [casini]
  exact (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans (residual p q h)

/-- Center the test before Cauchy-Schwarz. -/
theorem test (p q : Law X) (h : supported p q) (f : X -> Prob) :
    (mean p f - mean q f)^2 <= rel p q := by
  let a := fun x => sqrt (p.mass x) - sqrt (q.mass x)
  let b := fun x => (sqrt (p.mass x) + sqrt (q.mass x))*((f x).val-1/2)
  have eq : (Finset.univ.sum fun x => a x*b x) = mean p f - mean q f := by
    have term (x : X) : a x*b x =
        (p.mass x*(f x).val-q.mass x*(f x).val)-(p.mass x-q.mass x)/2 := by
      dsimp [a,b]
      rw [<- mul_assoc, mul_comm (_-_) (_+_), <- sq_sub_sq, sq_sqrt (p.pos x), sq_sqrt (q.pos x)]
      ring
    simp_rw [term]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, <- Finset.sum_div,
      Finset.sum_sub_distrib,p.total,q.total]
    simp [mean]
  have small : (Finset.univ.sum fun x => (b x)^2) <= 1 := by
    have term (x : X) : (b x)^2 <= (p.mass x+q.mass x)/2 := by
      dsimp [b]
      rw [mul_pow]
      have t := mul_nonneg (f x).property.1 (sub_nonneg.mpr (f x).property.2)
      apply (mul_le_mul_of_nonneg_left (show ((f x).val-1/2)^2 <= 1/4 by
        linarith) (sq_nonneg _)).trans
      linarith only [sq_nonneg (sqrt (p.mass x)-sqrt (q.mass x)),
        sq_sqrt (p.pos x), sq_sqrt (q.pos x)]
    have k := Finset.sum_le_sum (s := Finset.univ) (fun x _ => term x)
    rw [<- Finset.sum_div, Finset.sum_add_distrib,p.total,q.total] at k
    exact k.trans (by norm_num)
  rw [<- eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b).trans
    ((mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) small).trans
      (residual p q h))

def send (p : Law X) (K : X -> Law Y) : Law Y where
  mass y := Finset.univ.sum fun x => p.mass x*(K x).mass y
  pos y := Finset.sum_nonneg fun x _ => mul_nonneg (p.pos x) ((K x).pos y)
  total := by
    rw [Finset.sum_comm]
    simp_rw [<- Finset.mul_sum, Law.total, mul_one]
    exact p.total

def joint (p : Law X) (K : X -> Law Y) : Law (Prod X Y) where
  mass i := p.mass i.1 * (K i.1).mass i.2
  pos i := mul_nonneg (p.pos _) ((K _).pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [<- Finset.mul_sum, Law.total, mul_one]
    exact p.total

def reverse (q : Law X) (K : X -> Law Y) (hq : forall y, 0 < (send q K).mass y)
    (y : Y) : Law X where
  mass x := q.mass x*(K x).mass y / (send q K).mass y
  pos x := div_nonneg (mul_nonneg (q.pos x) ((K x).pos y)) (hq y).le
  total := by
    rw [<- Finset.sum_div]
    exact div_self (hq y).ne'

def restored (p : Law X) (K : X -> Law Y) (R : Y -> Law X) : Law (Prod X Y) where
  mass i := (send p K).mass i.2 * (R i.2).mass i.1
  pos i := mul_nonneg ((send p K).pos _) ((R _).pos _)
  total := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [<- Finset.mul_sum, Law.total, mul_one]
    exact (send p K).total

variable (p q : Law X) (K : X -> Law Y) (hq : forall y, 0 < (send q K).mass y)

private theorem marginal (x : X) (y : Y) :
    p.mass x * (K x).mass y <= (send p K).mass y :=
  Finset.single_le_sum (f := fun i => p.mass i*(K i).mass y)
    (fun i _ => mul_nonneg (p.pos i) ((K i).pos y)) (Finset.mem_univ x)

include hq in
theorem reconstruct_support (h : supported p q) :
    supported (joint p K) (restored p K (reverse q K hq)) := by
  rintro i a
  change 0 < p.mass i.1 * (K i.1).mass i.2 at a
  have v := pos_of_mul_pos_right a (p.pos i.1)
  have r := h i.1 (pos_of_mul_pos_left a v.le)
  exact mul_pos (a.trans_le (marginal p K _ _)) (div_pos (mul_pos r v) (hq _))

/-- Chain rule as an exact deficit. Keep the noisy output together
with a reconstruction sampled from the reference posterior. -/
theorem deficit (h : supported p q) :
    rel p q - rel (send p K) (send q K) =
      rel (joint p K) (restored p K (reverse q K hq)) := by
  let f := fun x => log (p.mass x) - log (q.mass x)
  let g := fun y => log ((send p K).mass y) - log ((send q K).mass y)
  have a : rel p q = Finset.univ.sum fun x =>
      Finset.univ.sum fun y => p.mass x*(K x).mass y*f x := by
    simp_rw [<- Finset.sum_mul, <- Finset.mul_sum, Law.total, mul_one]
    rfl
  have b : rel (send p K) (send q K) = Finset.univ.sum fun x =>
      Finset.univ.sum fun y => p.mass x*(K x).mass y*g y := by
    rw [Finset.sum_comm]
    simp_rw [<- Finset.sum_mul]
    rfl
  rw [a,b,<- Finset.sum_sub_distrib,rel,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [<- Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp only [joint,restored,reverse,f,g]
  rcases (p.pos x).eq_or_lt with z|u
  . rw [<- z]; ring
  rcases ((K x).pos y).eq_or_lt with z|v
  . rw [<- z]; ring
  have w := (mul_pos u v).trans_le (marginal p K x y)
  have r := mul_pos (h x u) v
  rw [log_mul u.ne' v.ne', log_mul w.ne' (div_pos r (hq y)).ne',
      log_div r.ne' (hq y).ne',log_mul (h x u).ne' v.ne']
  ring

theorem joint_tests (R : Y -> Law X) (f : X -> Prob) :
    mean (joint p K) (fun i => f i.1) = mean p f /\
    mean (restored p K R) (fun i => f i.1) = mean (send p K) (pull R f) := by
  constructor
  . unfold mean
    rw [Fintype.sum_prod_type]
    simp only [joint]
    simp_rw [<- Finset.sum_mul, <- Finset.mul_sum, Law.total, mul_one]
  . unfold mean
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [restored,pull,mean,Finset.mul_sum,mul_assoc]

include hq in
theorem recover (h : supported p q) (f : X -> Prob) :
    (mean (send p K) (pull (reverse q K hq) f) - mean p f)^2 <=
      rel p q - rel (send p K) (send q K) := by
  cases joint_tests p K (reverse q K hq) f
  rename_i a b
  have k := test _ _ (reconstruct_support p q K hq h) (fun i => f i.1)
  rw [a,b,<- deficit p q K hq h] at k
  linarith only [k]

include hq in
/-- A single reference and one reverse kernel must work for all
hypotheses. The reference need not be one of those hypotheses. -/
theorem translate (P : S -> Law X) (hs : forall s, supported (P s) q)
    {e : Real} (he : 0 <= e)
    (loss : forall s, rel (P s) q - rel (send (P s) K) (send q K) <= e^2) :
    Simulates (fun s => send (P s) K) P e := by
  refine Exists.intro (reverse q K hq) (fun s f => ?_)
  have k := (recover (P s) q K hq (hs s) f).trans (loss s)
  exact (sq_le_sq.mp k).trans_eq (abs_of_nonneg he)

end Observer.ModularGap
