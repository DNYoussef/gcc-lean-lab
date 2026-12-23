import FlagFisher
import ModularGap

/-! Equality of finite statistical experiments relative to a single
full-support member. No tomography or quantum channel claim. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Sufficiency
open Translation FlagFisher DualReading ModularGap Real
variable {X Y S : Type} [Fintype X] [Fintype Y]

theorem data_processing (p q : Law X) (K : X -> Law Y)
    (h : forall x, 0 < q.mass x) (g : forall y, 0 < (send q K).mass y) :
    rel (send p K) (send q K) <= rel p q := by
  apply sub_nonneg.mp
  exact (sq_nonneg _).trans (recover p q K g (fun i _ => h i) (fun _ => lo))

theorem exact_law (p : Law X) (R : X -> Law Y) (q : Law Y)
    (h : forall f, |mean p (pull R f)-mean q f| <= 0) : send p R = q := by
  classical
  have eq : (send p R).mass = q.mass := by
    funext y
    let f := fun j => if j = y then hi else lo
    have e := sub_eq_zero.mp (abs_nonpos_iff.mp (h f))
    have value (j : Y) : (f j).val = if j = y then 1 else 0 := by
      by_cases h : j = y <;> simp [f,h,hi,lo]
    simpa [mean,pull,value,send] using e
  cases q
  generalize send p R = s at *
  cases s
  congr

/-- The presence of the reference among the hypotheses is important
for the converse. One kernel must recover it as well. -/
theorem equality_iff (P : S -> Law X) (K : X -> Law Y) (r : S)
    (h : forall x, 0 < (P r).mass x)
    (g : forall y, 0 < (send (P r) K).mass y) :
    (forall s, rel (P s) (P r) = rel (send (P s) K) (send (P r) K)) <->
      Simulates (fun s => send (P s) K) P 0 := by
  constructor
  . intro eq
    apply translate (P r) K g P (fun _ x _ => h x) le_rfl
    intro s
    rw [eq,sub_self]
    exact sq_nonneg _
  . intro sim
    cases sim; rename_i R k
    have restores (s : S) := exact_law (send (P s) K) R (P s) (k s)
    intro s
    have rev := data_processing (send (P s) K) (send (P r) K) R g (by rw [restores]; exact h)
    rw [restores,restores] at rev
    exact le_antisymm rev (data_processing _ _ K h g)

def merge : Fin 3 -> Law Bool := fun i => binaryLaw (if i = 0 then lo else hi)

theorem compressed (w : Split) (p : Prob) : send (full w p) merge = bit w p := by
  apply exact_law
  intro f
  simp [mean,full,triple,bit,pull,merge,binaryLaw,Fin.sum_univ_succ,lo,hi]
  ring

/-- For this affine split, a single local Fisher equality characterizes
preservation of all relative entropies to the same reference. -/
theorem local_global (w : Split) (p : Prob) (hy : u w p < 1)
    (hn : w.c*p.val < u w p) (hr : 0 < w.c*p.val) :
    info (full w) p = info (bit w) p <->
      forall s, rel (full w s) (full w p) = rel (bit w s) (bit w p) := by
  have a : forall i, 0 < (full w p).mass i := by
    intro i
    fin_cases i <;> simp [full,triple] <;> linarith
  have b : forall i, 0 < (send (full w p) merge).mass i := by
    rw [compressed]
    intro i
    cases i <;> simp [bit] <;> linarith
  have k := equality_iff (full w) merge p a b
  simp only [compressed] at k
  exact (equal_iff_recover w p hy hn hr).trans k.symm

/-- The clock's rejection tag costs relative entropy even though
equal-prior endpoint discrimination alone did not need it. -/
theorem clock_strict :
    Exists fun s => rel (bit clock s) (bit clock FlagFisher.midpoint) <
      rel (full clock s) (full clock FlagFisher.midpoint) := by
  have k := local_global clock FlagFisher.midpoint (by norm_num [u,ClockFilter.mix,clock,FlagFisher.midpoint])
    (by norm_num [u,ClockFilter.mix,clock,FlagFisher.midpoint]) (by norm_num [clock,FlagFisher.midpoint])
  by_contra! h
  have eq := k.mpr (fun s => le_antisymm (h s) (by
    rw [<- compressed, <- compressed]
    apply data_processing
    . intro i
      fin_cases i <;> norm_num [full,triple,clock,FlagFisher.midpoint,u,ClockFilter.mix]
    . rw [compressed]
      intro i
      cases i <;> norm_num [bit,clock,FlagFisher.midpoint,u,ClockFilter.mix]))
  rw [clock_midpoint.1,clock_midpoint.2.1] at eq
  norm_num at eq

/-- An explicit finite-dimensional first law remainder. Under a
linear perturbation, the modular energy change and entropy change
agree up to a term bounded by a quadratic. No field equation enters. -/
theorem remainder (p q : Law X) (v : X -> Real) (t : Real)
    (hq : forall x, 0 < q.mass x) (path : forall x, p.mass x = q.mass x+t*v x) :
    let gap := (energy p q-energy q q) - (entropy p-entropy q)
    0 <= gap /\ gap <= t^2 * Finset.univ.sum (fun x => (v x)^2/q.mass x) := by
  intro gap
  refine And.intro (sub_nonneg.mpr (bound p q (fun x _ => hq x))) ?_
  unfold gap
  rw [casini]
  have term (x : X) : p.mass x*(log (p.mass x) - log (q.mass x)) <=
      (p.mass x-q.mass x)+t^2*((v x)^2/q.mass x) := by
    have a := hq x
    have iden : p.mass x*(p.mass x/q.mass x - 1) =
        (p.mass x-q.mass x)+t^2*((v x)^2/q.mass x) := by
      rw [path]
      field_simp
      ring
    rw [<- iden]
    rcases (p.pos x).eq_or_lt with z|h
    . simp [<- z]
    rw [<- log_div h.ne' a.ne']
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h a)) h.le
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => term x)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,p.total,q.total,
    sub_self,zero_add,<- Finset.mul_sum] at h
  exact h

/-- Squared basis overlaps have unit column sums as well as row
sums. We take these overlaps as input. This allows arbitrary doubly
stochastic tables, including ones that need not arise from a basis. -/
def columns (K : X -> Law Y) :=
  forall y, (Finset.univ.sum fun x => (K x).mass y) = 1

def spectral (p : Law X) (q : Law Y) (K : X -> Law Y) :=
  (energy (send p K) q - energy q q) - (entropy p - entropy q)

/-- Reading in the reference basis removes exactly the entropy
increase from the spectral gap. -/
theorem spectral_split (p : Law X) (q : Law Y) (K : X -> Law Y) :
    spectral p q K = rel (send p K) q + (entropy (send p K) - entropy p) := by
  rw [<- casini]
  unfold spectral
  ring

open Bridge

theorem spectral_cost (p : Law X) (q : Law Y) (K : X -> Law Y)
    (c : columns K) (h : supported (send p K) q) :
    spectral p q K = Finset.univ.sum fun x =>
      Finset.univ.sum fun y => (K x).mass y * Repricing.cost (p.mass x) (q.mass y) := by
  have step (x : X) (y : Y) :
      (K x).mass y * Repricing.cost (p.mass x) (q.mass y) =
        (q.mass y * (K x).mass y - p.mass x * (K x).mass y) +
        (-p.mass x*(K x).mass y*log (q.mass y) - Entropy.eta (p.mass x)*(K x).mass y) := by
    unfold Repricing.cost Entropy.eta
    rcases ((K x).pos y).eq_or_lt with z|v
    . simp [<- z]
    rcases (p.pos x).eq_or_lt with z|u
    . simp [<- z,mul_comm]
    have w : 0 < (send p K).mass y := (mul_pos u v).trans_le
      (Finset.single_le_sum (f := fun i => p.mass i*(K i).mass y)
        (fun i _ => mul_nonneg (p.pos i) ((K i).pos y)) (Finset.mem_univ x))
    rw [log_div (h y w).ne' u.ne']
    ring
  have a : (Finset.univ.sum fun x => Finset.univ.sum fun y =>
      q.mass y*(K x).mass y) = 1 := by
    rw [Finset.sum_comm]
    unfold columns at c
    simp_rw [<- Finset.mul_sum,c,mul_one]
    exact q.total
  have d : (Finset.univ.sum fun x => Finset.univ.sum fun y =>
      -p.mass x*(K x).mass y*log (q.mass y)) = energy (send p K) q := by
    rw [Finset.sum_comm]
    unfold energy
    apply Finset.sum_congr rfl
    intro y _
    rw [<- Finset.sum_mul]
    simp [send,neg_mul]
  simp_rw [step,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [a,d]
  simp_rw [<- Finset.mul_sum,Law.total,mul_one]
  rw [p.total]
  change _ = (1-1)+(energy (send p K) q-entropy p)
  rw [spectral,show energy q q = entropy q by rfl]
  ring

theorem spectral_bound (p : Law X) (q : Law Y) (K : X -> Law Y)
    (c : columns K) (h : supported (send p K) q) :
    (Finset.univ.sum fun x => Finset.univ.sum fun y =>
      (K x).mass y * Entropy.residual (p.mass x) (q.mass y)) <= spectral p q K := by
  rw [spectral_cost p q K c h]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  rcases ((K x).pos y).eq_or_lt with z|v
  . simp [<- z]
  apply mul_le_mul_of_nonneg_left _ v.le
  apply Repricing.dominates (p.pos x) (q.pos y)
  intro u
  exact h y ((mul_pos u v).trans_le
    (Finset.single_le_sum (f := fun i => p.mass i*(K i).mass y)
      (fun i _ => mul_nonneg (p.pos i) ((K i).pos y)) (Finset.mem_univ x)))

theorem dephasing (p : Law X) (K : X -> Law Y) (c : columns K) :
    entropy p <= entropy (send p K) := by
  have r := spectral_bound p (send p K) K c (fun _ u => u)
  have k := (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg ((K x).pos y) (sq_nonneg _)).trans r
  unfold spectral at k
  linarith

end Observer.Sufficiency
