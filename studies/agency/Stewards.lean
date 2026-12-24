import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace Stewards

-- G is the sum of signed net gains before fees. Use the linear rule on
-- nonnegative gains. The last example tests a limited liability extension.
def award (mu n k G g : Real) : Real := mu * (G + k*g) / (n+k)

variable {I : Type} [Fintype I]

def total (g : I -> Real) : Real := Finset.sum Finset.univ g

theorem budget (g : I -> Real) (mu k : Real)
    (h : 0 < (Fintype.card I : Real) + k) :
    total (fun i => award mu (Fintype.card I) k (total g) (g i)) =
      mu * total g := by
  unfold total award
  simp only [div_eq_mul_inv]
  rw [<- Finset.sum_mul, <- Finset.mul_sum, Finset.sum_add_distrib,
      <- Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem nonnegative {mu n k G g : Real} (hm : 0 <= mu) (hn : 0 < n)
    (hk : 0 <= k) (hG : 0 <= G) (hg : 0 <= g) :
    0 <= award mu n k G g :=
  div_nonneg (mul_nonneg hm (add_nonneg hG (mul_nonneg hk hg))) (by linarith)

-- Covers a gain on one's own mandate and a gain on a different one.
theorem shared {mu n k G H g h : Real} (hm : 0 < mu) (hn : 0 < n)
    (hk : 0 <= k) (up : G < H) (own : g <= h) :
    award mu n k G g < award mu n k H h :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (add_lt_add_of_lt_of_le up (mul_le_mul_of_nonneg_left own hk)) hm) (by linarith)

theorem rank {mu n k G g h : Real} (hm : 0 < mu) (hn : 0 < n)
    (hk : 0 < k) (own : g < h) :
    award mu n k G g < award mu n k G h := by
  apply div_lt_div_of_pos_right _ (add_pos hn hk)
  exact mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left own hk]) hm

theorem blend {mu n k G g : Real} (hn : 0 < n) (hk : 0 <= k) :
    award mu n k G g =
      mu * ((1-k/(n+k))*(G/n) + k/(n+k)*g) := by
  have hp : 0 < n+k := by linarith
  unfold award
  field_simp
  ring

def cost (mu n d : Real) : Real := 21/20 * mu*d/n

theorem productive {mu n k d : Real} (G g : Real)
    (hm : 0 < mu) (hn : 3 <= n) (hk : 0 <= k) (hd : 0 < d) :
    award mu n k G g < award mu n k (G+d) (g+d) - cost mu n d <->
      n/(20*n-21) < k := by
  have hp : 0 < n+k := by linarith
  have hn' : 0 < n := by linarith
  have hden : 0 < n*20-21 := by linarith
  unfold award cost
  field_simp
  constructor <;> intro h
  . apply lt_of_mul_lt_mul_left _ hd.le
    linarith
  . linarith [mul_lt_mul_of_pos_left h hd]

-- Own gain increases by d while another loses d + leak*d.
theorem honest {mu n k d : Real} (G g leak : Real)
    (hm : 0 < mu) (hn : 3 <= n) (hk : 0 <= k) (hd : 0 < d) :
    award mu n k (G-leak*d) (g+d) < award mu n k G g <-> k < leak := by
  have hp : 0 < n+k := by linarith
  unfold award
  field_simp
  constructor <;> intro h
  . apply lt_of_mul_lt_mul_right _ hd.le
    linarith
  . linarith [mul_lt_mul_of_pos_right h hd]

inductive Move where
  | idle | work | divert | both
  deriving DecidableEq

-- G and g include all other mandates' actions with this one idle.
def utility (mu n k d G g : Real) : Move -> Real
  | .idle => award mu n k G g
  | .work => award mu n k (G+d) (g+d) - cost mu n d
  | .divert => award mu n k (G-1/8*d) (g+d)
  | .both => award mu n k (G+d-1/8*d) (g+d+d) - cost mu n d

def best (u : Move -> Real) : Prop := forall a, Ne a Move.work -> u a < u .work

theorem incentives {mu n k d : Real} (G g : Real)
    (hm : 0 < mu) (hn : 3 <= n) (hk : 0 <= k) (hd : 0 < d) :
    best (utility mu n k d G g) <-> n/(20*n-21) < k /\ k < 1/8 := by
  have p := productive G g hm hn hk hd
  have r := honest (G+d) (g+d) (1/8) hm hn hk hd
  constructor
  . intro h
    refine And.intro (p.mp (h .idle (by decide))) (r.mp ?_)
    have b := h .both (by decide)
    simp only [utility] at b
    linarith
  . intro hw a ha
    have effort := p.mpr hw.1
    have noPoach := r.mpr hw.2
    cases a with
    | idle => exact effort
    | work => simp at ha
    | divert => exact lt_trans ((honest G g (1/8) hm hn hk hd).mpr hw.2) effort
    | both => simp only [utility]; linarith

theorem tenth {mu n d : Real} (G g : Real)
    (hm : 0 < mu) (hn : 3 <= n) (hd : 0 < d) :
    best (utility mu n (1/10) d G g) := by
  rw [incentives G g hm hn (by norm_num) hd]
  have hden : 0 < n*20-21 := by linarith
  constructor
  . field_simp
    linarith
  . norm_num

theorem fivePercent {mu n d : Real} (G g : Real)
    (hm : 0 < mu) (hn : 3 <= n) (hd : 0 < d) :
    (n/19)/(n+n/19) = 1/20 /\
    utility mu n (n/19) d G g .work < utility mu n (n/19) d G g .both := by
  have hn' : 0 < n := by linarith
  have hp : 0 < n + n/19 := by linarith
  constructor
  . field_simp
    ring
  . simp only [utility]
    unfold award
    field_simp
    linarith [mul_le_mul_of_nonneg_left hn (mul_pos hm hd).le, mul_pos hm hd]

-- Full profile. Each sleeve has one potential attacker, with no fixed
-- point and no attacker assigned twice. No statistical independence is used.
def own (d : Real) : Move -> Real
  | .idle => 0
  | .work | .divert => d
  | .both => d+d

def damage (d : Real) : Move -> Real
  | .idle | .work => 0
  | .divert | .both => 9/8*d

def spent (c : Real) : Move -> Real
  | .idle | .divert => 0
  | .work | .both => c

def gain (b : I -> Real) (p : Equiv I I) (d : Real) (s : I -> Move) (i : I) :=
  b i + own d (s i) - damage d (s (p i))

omit [Fintype I] in
theorem positive (b : I -> Real) (p : Equiv I I) (d : Real) (s : I -> Move)
    (hd : 0 < d) (i : I) (floor : 9/8*d < b i) : 0 < gain b p d s i := by
  have a : 0 <= own d (s i) := by cases s i <;> simp only [own] <;> linarith
  have h : damage d (s (p i)) <= 9/8*d := by
    cases s (p i) <;> simp only [damage] <;> linarith
  unfold gain
  linarith

def delta (d : Real) (a : Move) := own d a - damage d a

theorem accounts (b : I -> Real) (p : Equiv I I) (d : Real) (s : I -> Move) :
    total (gain b p d s) = total b + total (fun i => delta d (s i)) := by
  unfold total gain delta
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp p (fun j => damage d (s j))]
  ring

variable [DecidableEq I]

def background (b : I -> Real) (d : Real) (s : I -> Move) (i : I) : Real :=
  total b + Finset.sum (Finset.univ.erase i) (fun j => delta d (s j))

theorem changing (b : I -> Real) (p : Equiv I I) (d : Real)
    (s : I -> Move) (i : I) (a : Move) :
    total (gain b p d (Function.update s i a)) = background b d s i + delta d a := by
  rw [accounts]
  unfold background total
  rw [<- Finset.add_sum_erase _ (fun j => delta d (Function.update s i a j))
    (Finset.mem_univ i), Function.update_self]
  have same : Finset.sum (Finset.univ.erase i)
      (fun j => delta d (Function.update s i a j)) =
      Finset.sum (Finset.univ.erase i) (fun j => delta d (s j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [same]
  ring

def pay (mu k d : Real) (b : I -> Real) (p : Equiv I I) (s : I -> Move) (i : I) :=
  award mu (Fintype.card I) k (total (gain b p d s)) (gain b p d s i) -
    spent (cost mu (Fintype.card I) d) (s i)

theorem profile {mu k d : Real} (b : I -> Real) (p : Equiv I I) (s : I -> Move)
    (i : I) (distinct : Ne (p i) i) (hm : 0 < mu) (hn : 3 <= (Fintype.card I : Real))
    (hk : 0 <= k) (hd : 0 < d) :
    best (fun a => pay mu k d b p (Function.update s i a) i) <->
      (Fintype.card I : Real)/(20*(Fintype.card I : Real)-21) < k /\ k < 1/8 := by
  let G := background b d s i
  let g := b i - damage d (s (p i))
  have bridge : (fun a => pay mu k d b p (Function.update s i a) i) =
      utility mu (Fintype.card I) k d G g := by
    funext a
    unfold pay G
    rw [changing]
    unfold gain g
    rw [Function.update_self, Function.update_of_ne distinct]
    cases a <;> simp only [utility, spent, own, delta, damage, award] <;> ring
  rw [bridge]
  exact incentives G g hm hn hk hd

-- Anyone who changes action from the all-work profile loses even if
-- others change too. No side payments or changes in the action menu.
theorem joint {mu k d : Real} (b : I -> Real) (p : Equiv I I) (s : I -> Move)
    (i : I) (distinct : Ne (p i) i) (hm : 0 < mu) (hn : 3 <= (Fintype.card I : Real))
    (hk : 0 <= k) (hd : 0 < d)
    (win : (Fintype.card I : Real)/(20*(Fintype.card I : Real)-21) < k /\ k < 1/8)
    (changed : Ne (s i) Move.work) :
    pay mu k d b p s i < pay mu k d b p (fun _ => .work) i := by
  let w : I -> Move := fun _ => .work
  let t := Function.update w i (s i)
  have row : t i = s i := Function.update_self _ _ _
  have better : pay mu k d b p t i < pay mu k d b p w i := by
    have improve := (profile b p w i distinct hm hn hk hd).mpr win (s i) changed
    have reset : Function.update w i Move.work = w := by
      funext j
      by_cases h : j = i
      . subst j; exact Function.update_self _ _ _
      . exact Function.update_of_ne h _ _
    dsimp only at improve
    rw [reset] at improve
    exact improve
  have fund : total (gain b p d s) <= total (gain b p d t) := by
    rw [accounts, accounts]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro j _
    by_cases h : j = i
    . subst j; rw [row]
    . unfold t
      rw [Function.update_of_ne h]
      cases s j <;> simp only [delta, w, damage, own] <;> linarith
  have mandate : gain b p d s i <= gain b p d t i := by
    unfold gain
    rw [row]
    have none : t (p i) = .work := Function.update_of_ne distinct _ _
    rw [none]
    cases s (p i) <;> simp only [damage] <;> linarith
  apply lt_of_le_of_lt _ better
  unfold pay award
  rw [row]
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add fund (mul_le_mul_of_nonneg_left mandate hk)) hm.le)
    (show 0 <= (Fintype.card I : Real)+k by linarith)
  linarith

-- An absolute effort cost can break feasibility even if a proportional
-- cost would pass. This is the supremum over k below the diversion bound.
theorem ceiling {mu n k d : Real} (G g : Real)
    (hm : 0 < mu) (hn : 3 <= n) (hk : 0 <= k) (hd : 0 < d) (guard : k < 1/8) :
    award mu n k (G+d) (g+d) - award mu n k G g < 9*mu*d/(8*n+1) := by
  have hp : 0 < n+k := by linarith
  have den : 0 < n*8+1 := by linarith
  unfold award
  rw [<- sub_div]
  field_simp
  linarith [mul_pos (sub_pos.mpr guard) (mul_pos hd (show 0 < n-1 by linarith))]

-- Limited liability example, two other mandates each earn one quarter.
-- A fund loss zeros all awards. The only positive-total states have no losses.
def capped (g : Real) : Real :=
  if g+1/2 <= 0 then 0 else award (1/10) 3 (1/10) (g+1/2) g

theorem risk :
    ((3+1/2) + (-2+1/2))/2 < (1+1/2 : Real) /\
    capped 1 < (capped 3 + capped (-2))/2 := by
  norm_num [capped, award]

-- Attribution variant. A charge moves credit to the designated target.
-- f is the share of actual harm attributed. e*d is falsely charged for work.
def charge (d f e : Real) (a : Move) := f * damage d a + spent (e*d) a

def credit (b : I -> Real) (p : Equiv I I) (d f e : Real)
    (s : I -> Move) (i : I) :=
  gain b p d s i - charge d f e (s i) + charge d f e (s (p i))

omit [DecidableEq I] in
theorem conserved (b : I -> Real) (p : Equiv I I) (d f e : Real) (s : I -> Move) :
    total (credit b p d f e s) = total (gain b p d s) := by
  unfold total credit
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp p (fun j => charge d f e (s j))]
  ring

omit [DecidableEq I] in
theorem corrected_budget (b : I -> Real) (p : Equiv I I) (d f e : Real)
    (s : I -> Move) (hn : 0 < (Fintype.card I : Real)) :
    let n := (Fintype.card I : Real)
    total (fun i => award (1/10) n (n/19) (total (gain b p d s))
      (credit b p d f e s i)) = 1/10 * total (gain b p d s) := by
  dsimp only
  rw [<- conserved b p d f e s]
  exact budget _ _ _ (by linarith)

omit [Fintype I] [DecidableEq I] in
theorem credit_positive (b : I -> Real) (p : Equiv I I) (d f e : Real)
    (s : I -> Move) (i : I) (hd : 0 < d)
    (hf : 0 <= f) (hf' : f <= 1) (he : 0 <= e) (he' : e <= 1)
    (floor : 2*d < b i) : 0 < credit b p d f e s i := by
  have act : -(d/8) <= own d (s i) - charge d f e (s i) := by
    cases s i <;> simp only [charge, own, damage, spent] <;>
      linarith [mul_le_mul_of_nonneg_right he' hd.le, mul_le_mul_of_nonneg_right hf' hd.le]
  have hit : -(9/8*d) <= charge d f e (s (p i)) - damage d (s (p i)) := by
    cases s (p i) <;> simp only [charge, damage, spent] <;>
      linarith [mul_nonneg he hd.le, mul_nonneg hf hd.le]
  unfold credit gain
  linarith

theorem localShare {n : Real} (hn : 0 < n) (G g : Real) :
    award (1/10) n (n/19) G g = (19/n * G + g)/200 := by
  unfold award
  field_simp
  ring

def workNet (n d e : Real) := d/200 * (1/5 + 19/n - e)
def deterrence (n d f : Real) := d/1600 * (9*f + 19/n - 8)

def scored (n d f e z : Real) : Move -> Real
  | .idle => z
  | .work => z + workNet n d e
  | .divert => z - deterrence n d f
  | .both => z + workNet n d e - deterrence n d f

theorem threshold {n d : Real} (f e z : Real) (hd : 0 < d) :
    best (scored n d f e z) <-> e < 1/5 + 19/n /\ (8 - 19/n)/9 < f := by
  have w : 0 < workNet n d e <-> e < 1/5 + 19/n := by
    unfold workNet
    rw [mul_pos_iff_of_pos_left (by linarith : 0 < d/200), sub_pos]
  have r : 0 < deterrence n d f <-> (8 - 19/n)/9 < f := by
    unfold deterrence
    rw [mul_pos_iff_of_pos_left (by linarith : 0 < d/1600)]
    constructor <;> intro h <;> linarith
  rw [<- w, <- r]
  constructor
  . intro h
    have a := h .idle (by decide)
    have c := h .both (by decide)
    simp only [scored] at a c
    constructor <;> linarith
  . intro h a ha
    cases a <;> simp only [scored] <;> first | linarith | exact (ha rfl).elim

def adjusted (d f e : Real) (b : I -> Real) (p : Equiv I I) (s : I -> Move) (i : I) :=
  let n := (Fintype.card I : Real)
  award (1/10) n (n/19) (total (gain b p d s)) (credit b p d f e s i)
    - spent (d/250) (s i)

theorem attribution {d : Real} (f e : Real) (b : I -> Real) (p : Equiv I I)
    (s : I -> Move) (i : I) (distinct : Ne (p i) i)
    (hn : 0 < (Fintype.card I : Real)) (hd : 0 < d) :
    best (fun a => adjusted d f e b p (Function.update s i a) i) <->
    e < 1/5 + 19/(Fintype.card I : Real) /\
      (8 - 19/(Fintype.card I : Real))/9 < f := by
  let n := (Fintype.card I : Real)
  let z := (19/n * background b d s i + (b i - damage d (s (p i)) +
    charge d f e (s (p i))))/200
  have bridge : (fun a => adjusted d f e b p (Function.update s i a) i) =
      scored n d f e z := by
    funext a
    simp only [adjusted, changing, localShare hn, credit, gain,
      Function.update_self, Function.update_of_ne distinct]
    cases a <;> simp only [scored, workNet, deterrence, delta, spent, own,
      damage, charge, z, n] <;> ring
  rw [bridge]
  exact threshold f e z hd

theorem coverage {n d : Real} (z : Real) (hn : 0 < n) (hd : 0 < d) :
    best (scored n d (9/10) 0 z) := by
  rw [threshold _ _ _ hd]
  have hp : 0 < 19/n := div_pos (by norm_num) hn
  constructor <;> linarith

theorem missed {n d : Real} (z : Real) (hn : 24 <= n) (hd : 0 < d) :
    scored n d (4/5) 0 z .work < scored n d (4/5) 0 z .both := by
  have hn' : 0 < n := by linarith
  have loss : 9*(4/5) + 19/n - 8 < 0 := by field_simp; linarith
  have neg := mul_neg_of_pos_of_neg (show 0 < d/1600 by linarith) loss
  simp only [scored, deterrence]
  linarith

theorem mistaken {n d : Real} (z : Real) (hn : 380 < n) (hd : 0 < d) :
    scored n d (9/10) (1/4) z .work < scored n d (9/10) (1/4) z .idle := by
  have hn' : 0 < n := by linarith
  have loss : 1/5 + 19/n - 1/4 < 0 := by field_simp; linarith
  have neg := mul_neg_of_pos_of_neg (show 0 < d/200 by linarith) loss
  simp only [scored, workNet]
  linarith

end Stewards
