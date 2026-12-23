import Sufficiency

/-! Two independent binary readings. The retained marginal identifies
the parameter as a population quantity, but a single draw need not
simulate the missing measurement. -/
set_option autoImplicit false
noncomputable section
namespace Observer.TwoDetectors
open Translation ModularGap DualReading

abbrev Param := {t : Real // -1 <= t /\ t <= 1}

def x (t : Real) := (2+t)/4
def y (t : Real) := (2+t^2)/4

def first (t : Param) : Prob :=
  Subtype.mk (x t.val) (by unfold x; constructor <;> linarith [t.property.1,t.property.2])
def second (t : Param) : Prob :=
  Subtype.mk (y t.val) (by
    unfold y
    constructor <;> nlinarith [t.property.1,t.property.2])

def kept (t : Param) := binaryLaw (first t)
def both (t : Param) := joint (kept t) (fun _ => binaryLaw (second t))

def atom (p : Real) (b : Bool) := if b then p else 1-p
def row (b : Bool) (t : Real) := atom (x t) b
def pair (i : Prod Bool Bool) (t : Real) := row i.1 t * atom (y t) i.2

theorem curves (t : Param) (i : Prod Bool Bool) :
    (kept t).mass i.1 = row i.1 t.val /\
    (both t).mass i = pair i t.val /\ 0 < pair i t.val := by
  refine And.intro rfl (And.intro rfl ?_)
  have k := t.property
  unfold pair row atom x y
  apply mul_pos <;> split <;> nlinarith [k.1,k.2]

theorem identify (t : Param) : 4 * (kept t).mass true - 2 = t.val := by
  change 4*x t.val - 2 = _
  unfold x
  ring

def center : Param := Subtype.mk 0 (by norm_num)

private theorem dx (b : Bool) :
    HasDerivAt (row b) (if b then 1/4 else -1/4) 0 := by
  have h : HasDerivAt x (1/4) 0 := ((hasDerivAt_id' (0 : Real)).const_add 2).div_const 4
  cases b
  . convert h.const_sub 1 using 1
    norm_num
  . exact h

private theorem dy (b : Bool) :
    HasDerivAt (fun t => atom (y t) b) 0 0 := by
  have h : HasDerivAt y 0 0 := by
    simpa [y] using (((hasDerivAt_id' (0 : Real)).fun_pow 2).const_add 2).div_const 4
  cases b
  . simpa [atom] using h.const_sub 1
  . exact h

private theorem dp (i : Prod Bool Bool) :
    HasDerivAt (pair i) (if i.1 then 1/8 else -1/8) 0 := by
  have h := (dx i.1).mul (dy i.2)
  convert h using 1
  cases i with
  | mk a b => cases a <;> cases b <;> norm_num [atom,y]

theorem same_information :
    FlagFisher.fisher (kept center).mass (fun b => deriv (row b) 0) = 1/4 /\
    FlagFisher.fisher (both center).mass (fun i => deriv (pair i) 0) = 1/4 := by
  have a := fun b => (dx b).deriv
  have d := fun i => (dp i).deriv
  norm_num [FlagFisher.fisher,a,d,kept,both,joint,binaryLaw,center,first,second,
    x,y,Fintype.sum_prod_type]

private theorem avg (t : Param) (f : Bool -> Prob) :
    mean (kept t) f = x t.val * (f true).val + (1-x t.val)*(f false).val := by
  simp [mean,kept,binaryLaw,first]

def seeY (i : Prod Bool Bool) : Prob := if i.2 then hi else lo

theorem read_y (t : Param) : mean (both t) seeY = y t.val := by
  simp [mean,both,joint,Fintype.sum_prod_type,seeY,hi,lo,binaryLaw,kept,first,second]
  ring

/-- Every rule on one retained bit has an affine success curve.
The quadratic marginal has midpoint defect 1/4. -/
theorem lower (g : Bool -> Prob) (e : Real)
    (fits : forall t, |mean (kept t) g - y t.val| <= e) : 1/8 <= e := by
  simp only [avg,x,y] at fits
  have a := (abs_le.mp (fits (Subtype.mk (-1) (by norm_num)))).1
  have b := (abs_le.mp (fits (Subtype.mk 1 (by norm_num)))).1
  have c := (abs_le.mp (fits center)).2
  norm_num [center] at a b c
  linarith

/-- The upper bound copies the actual first bit and appends a
fresh independent draw whose success probability is 5/8. -/
def fill (b : Bool) := joint (binaryLaw (if b then hi else lo))
  (fun _ => binaryLaw (Subtype.mk (5/8) (by norm_num)))

theorem sharp (e : Real) : Simulates kept both e <-> 1/8 <= e := by
  constructor
  . intro h
    cases h; rename_i K k
    apply lower (pull K seeY)
    intro t
    rw [<- read_y]
    exact k t seeY
  intro budget
  refine Exists.intro fill (fun t f => ?_)
  let diff := fun b => (f (b,true)).val - (f (b,false)).val
  have eq : mean (kept t) (pull fill f)-mean (both t) f =
      (5/8-y t.val)*(x t.val*diff true+(1-x t.val)*diff false) := by
    simp [diff,mean,pull,fill,Fintype.sum_prod_type,joint,kept,both,binaryLaw,hi,lo,first,second]
    ring
  have bound (b : Bool) : |diff b| <= 1 := by
    unfold diff
    exact abs_le.mpr (by constructor <;> linarith [(f (b,true)).property.1,
      (f (b,true)).property.2,(f (b,false)).property.1,(f (b,false)).property.2])
  have small : |5/8-y t.val| <= 1/8 := by
    unfold y
    apply abs_le.mpr
    constructor <;> nlinarith [t.property.1,t.property.2]
  have k : |x t.val*diff true+(1-x t.val)*diff false| <= 1 := by
    apply (abs_add_le _ _).trans
    have h : 0 <= x t.val := (first t).property.1
    have r : 0 <= 1-x t.val := sub_nonneg.mpr (first t).property.2
    rw [abs_mul,abs_mul,abs_of_nonneg h,abs_of_nonneg r]
    linarith only [mul_le_of_le_one_right h (bound true),mul_le_of_le_one_right r (bound false)]
  rw [eq,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) k).trans (small.trans budget)

open Polynomial

/-- Probability of a randomized yes from n independent first readings. -/
def batch (n : Nat) (f : (Fin n -> Bool) -> Prob) (t : Real) : Real :=
  Finset.univ.sum fun b => (Finset.univ.prod fun i => row (b i) t)*(f b).val

/-- A bounded number of readings cannot reproduce the second marginal
exactly for all parameters. The evaluation outside the parameter interval
is a polynomial identity check only. -/
theorem no_fixed_batch (n : Nat) (f : (Fin n -> Bool) -> Prob) :
    Not (forall t : Param, batch n f t.val = y t.val) := by
  intro matchesAll
  let z : Polynomial Real := (C 2 + X)*C (1/4)
  let T : Polynomial Real := (C 2 + X^2)*C (1/4)
  let P : Polynomial Real := Finset.univ.sum fun b : Fin n -> Bool =>
    (Finset.univ.prod fun i => if b i then z else 1-z)*C (f b).val
  have ez (r : Real) : eval r z = x r := by
    simp [z,x]
    ring
  have et (r : Real) : eval r T = y r := by
    simp [T,y]
    ring
  have ep (r : Real) : eval r P = batch n f r := by
    simp only [P,batch,eval_finset_sum,eval_mul,eval_prod,eval_C]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    cases b i <;> simp [row,atom,ez]
  have eq : P = T := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite (show (-1:Real) < 1 by norm_num)).mono
    intro r hr
    change eval r P = eval r T
    rw [ep, et]
    exact matchesAll (Subtype.mk r hr)
  have outside := congrArg (eval (-2:Real)) eq
  rw [ep,et,batch,Finset.sum_eq_single (fun _ => false)] at outside
  . norm_num [row,atom,x,y] at outside
    linarith [(f (fun _ => false)).property.2]
  . intro b _ ne
    have h : Exists fun i => b i = true := by
      by_contra bad
      apply ne
      funext i
      cases g : b i
      . rfl
      . exact False.elim (bad (Exists.intro i g))
    cases h; rename_i i hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by norm_num [hi,row,atom,x]),zero_mul]
  . simp

end Observer.TwoDetectors
