import Translation

/-! Finite classical form of Combes et al., arXiv:1309.6620v4,
Eqs. (6), (22) and the last inequality of (30). -/
set_option autoImplicit false
noncomputable section
namespace Observer.FlagFisher
open Translation DualReading ClockFilter

variable {X : Type} [Fintype X]

/-- Tangent form of Fisher information. On positive support, d is
the derivative of the masses p with respect to one real parameter. -/
def fisher (p d : X -> Real) : Real := Finset.univ.sum fun x => (d x)^2 / p x

def binary (s r : Real) := r^2 / (s*(1-s))

/-- Normalize the kept masses p and apply the quotient rule to their slopes d.
The keep probability s and its slope r are checked in decomposition. -/
def conditional (p d : X -> Real) (s r : Real) :=
  fisher (fun x => p x / s) (fun x => (s*d x - r*p x)/s^2)

theorem decomposition (p d : X -> Real) (s r : Real)
    (hp : forall x, 0 < p x) (hs : 0 < s) (hf : s < 1)
    (mass : Finset.univ.sum p = s) (slope : Finset.univ.sum d = r) :
    fisher p d + (-r)^2 / (1-s) = s * conditional p d s r + binary s r := by
  have atom (x : X) : (d x)^2 / p x =
      s * (((s*d x-r*p x)/s^2)^2 / (p x/s)) +
      (2*r/s * d x - (r/s)^2 * p x) := by
    have hx := hp x
    field_simp
    ring
  have hr : 0 < 1-s := sub_pos.mpr hf
  unfold conditional fisher binary
  simp_rw [atom]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, <- Finset.mul_sum,
      <- Finset.mul_sum, <- Finset.mul_sum, mass, slope, neg_sq]
  field_simp
  ring

theorem per_trial (p d : X -> Real) (s r : Real)
    (hp : forall x, 0 < p x) (hs : 0 < s) (hf : s < 1)
    (mass : Finset.univ.sum p = s) (slope : Finset.univ.sum d = r) :
    s * conditional p d s r <= fisher p d + (-r)^2 / (1-s) := by
  rw [decomposition p d s r hp hs hf mass slope]
  apply le_add_of_nonneg_right
  unfold binary
  exact div_nonneg (sq_nonneg _) (mul_nonneg hs.le (sub_nonneg.mpr hf.le))

/-- The endpoint difference is the slope for affine mixture laws. -/
def info (L : Prob -> Law X) (p : Prob) :=
  fisher (L p).mass (fun i => (L hi).mass i - (L lo).mass i)

def kept (w : Split) (p : Prob) : Fin 2 -> Real :=
  ![(full w p).mass 0, (full w p).mass 1]

def keptInfo (w : Split) (p : Prob) :=
  conditional (kept w p) (fun i => kept w hi i - kept w lo i) (1-w.c*p.val) (-w.c)

theorem clock_budget (p : Prob) (h : 0 < p.val) :
    info (full clock) p = (1-p.val/8) * keptInfo clock p + binary (1-p.val/8) (-1/8) := by
  have h1 := p.property.2
  have k := decomposition (kept clock p) (fun i => kept clock hi i - kept clock lo i)
    (1-p.val/8) (-1/8)
    (by intro i; fin_cases i <;> norm_num [kept,full,triple,u,mix,clock] <;> linarith)
    (by linarith) (by linarith)
    (by norm_num [kept,full,triple,u,mix,clock,Fin.sum_univ_succ]; ring)
    (by norm_num [kept,full,triple,u,mix,clock,lo,hi,Fin.sum_univ_succ])
  refine Eq.trans ?_ (Eq.trans k ?_)
  . norm_num [info,fisher,kept,full,triple,u,mix,clock,lo,hi,Fin.sum_univ_succ]
    ring
  . unfold keptInfo
    rw [show 1-clock.c*p.val = 1-p.val/8 by unfold clock; dsimp; ring,
        show -clock.c = -1/8 by norm_num [clock]]


private theorem merge (y n r a b c : Real) (hn : 0 < n) (hr : 0 < r) :
    a^2/y + (b^2/n + c^2/r) - (a^2/y + (b+c)^2/(n+r)) =
    (b*r-c*n)^2 / (n*r*(n+r)) := by
  rw [add_sub_add_left_eq_sub]
  field_simp
  ring

/-- The saved bit pools accepted no with rejection. Its loss is the
squared determinant of the two tangents divided by three masses. -/
theorem bit_loss (w : Split) (p : Prob) (hn : w.c*p.val < u w p)
    (hr : 0 < w.c*p.val) :
    info (full w) p - info (bit w) p =
      (w.a*w.c)^2 / ((u w p-w.c*p.val)*(w.c*p.val)*u w p) := by
  have m := merge (1-u w p) (u w p-w.c*p.val) (w.c*p.val)
    (w.a-w.b) (w.b-w.a-w.c) w.c (sub_pos.mpr hn) hr
  rw [sub_add_cancel,sub_add_cancel,
      show (w.b-w.a-w.c)*(w.c*p.val) - w.c*(u w p-w.c*p.val) = -(w.a*w.c) by
        unfold u mix; ring, neg_sq] at m
  refine Eq.trans ?_ m
  simp [info,fisher,full,triple,bit,lo,hi,u,mix,Fin.sum_univ_succ]
  ring

/-- In this affine family and at a positive-support point, one local
equality detects exact reconstruction throughout the mixture interval. -/
theorem equal_iff_recover (w : Split) (p : Prob) (_hy : u w p < 1)
    (hn : w.c*p.val < u w p) (hr : 0 < w.c*p.val) :
    info (full w) p = info (bit w) p <-> Simulates (bit w) (full w) 0 := by
  have hden : 0 < w.a+w.b := by linarith [w.low,w.rise]
  have hpos := mul_pos (mul_pos (sub_pos.mpr hn) hr) (hr.trans hn)
  rw [<- sub_eq_zero,bit_loss w p hn hr,recover_iff,loss,
      div_eq_zero_iff,or_iff_left hpos.ne',sq_eq_zero_iff]
  constructor
  . intro h
    rw [h,zero_div]
  . intro h
    by_contra g
    exact (div_pos (lt_of_le_of_ne (mul_nonneg w.low w.start) (Ne.symm g)) hden).not_ge h

def midpoint : Prob := Subtype.mk (1/2) (by norm_num)

theorem clock_midpoint :
    info (full clock) midpoint = 20/63 /\
    info (bit clock) midpoint = 12/77 /\
    binary (1-midpoint.val/8) (-1/8) = 4/15 /\
    keptInfo clock midpoint = 256/4725 := by
  norm_num [info,fisher,keptInfo,conditional,binary,kept,full,triple,bit,
    u,mix,clock,midpoint,lo,hi,Fin.sum_univ_succ]

end Observer.FlagFisher
