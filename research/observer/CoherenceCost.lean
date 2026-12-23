import ModeAccess

/-! Balanced two-state experiment in the common eigenbasis. -/
set_option autoImplicit false
noncomputable section
namespace Observer.CoherenceCost
open Acceleration ModeAccess DualReading Translation

def model : Mode := Mode.mk (1/2) (1/2) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)

/-- The even outcomes are the difference and sum of 00 and 11, in that order.
False is vacuum and true is excitation. -/
def view (v : Prob) (s : Bool) : Law (Fin 4) where
  mass := if s then ![(1+v.val)/4,0,1/2,(1-v.val)/4] else fun _ => 1/4
  pos i := by
    cases s <;> fin_cases i <;> simp <;> linarith [v.property.1,v.property.2]
  total := by cases s <;> simp [Fin.sum_univ_succ]; ring

def yes (v : Prob) (E : Effect) (s : Bool) : Real :=
  if s then excited model (attenuate v E) else mean (vacuum model) E.f

private theorem eval_yes (v : Prob) (E : Effect) :
    yes v E true = ((E.f 0).val + 2*(E.f 2).val + (E.f 3).val - 2*v.val*E.z)/4 := by
  have h := (probability model (attenuate v E)).2
  have sq : Real.sqrt (1/2* (1/2)) = 1/2 := by
    rw [<- pow_two,Real.sqrt_sq (by norm_num)]
  change excited model (attenuate v E) = _
  rw [<- sub_add_cancel (excited model _) (mean (vacuum model) (attenuate v E).f), <- h]
  rw [gain,show A model = 1/2*(1/2) by rfl,show B model = 1/2*(1/2) by norm_num [B,q,model],sq]
  simp [gap,mean,particle,vacuum,Fin.sum_univ_succ,attenuate,model,q]
  ring

/-- Restriction of an arbitrary effect to the common eigenbasis. -/
theorem readout (E : Effect) :
    Exists fun f => forall v s, mean (view v s) f = yes v E s := by
  let p (x : Real) (hx : x^2 = 1) : Prob := Subtype.mk (form E.f E.z 1 x / 2) (by
    have h := E.valid 1 x
    rw [hx] at h
    constructor <;> linarith)
  refine Exists.intro ![p (-1) (by norm_num), E.f 1, E.f 2, p 1 (by norm_num)] ?_
  intro v s
  cases s
  . simp [yes,mean,view,vacuum,model,q,Fin.sum_univ_succ,p,form]
    ring
  . rw [eval_yes]
    simp [mean,view,Fin.sum_univ_succ,p,form]
    ring

/-- Conversely every randomized postprocessing is a physical binary effect. -/
theorem implement (f : Fin 4 -> Prob) :
    Exists fun E => forall v s, yes v E s = mean (view v s) f := by
  let c : Prob := Subtype.mk (((f 0).val+(f 3).val)/2) (by
    constructor <;> linarith [(f 0).property,(f 3).property])
  let g : Fin 4 -> Prob := ![c,f 1,f 2,c]
  let z := ((f 3).val-(f 0).val)/2
  have valid (a b : Real) : 0 <= form g z a b /\ form g z a b <= a^2+b^2 := by
    simp [form,g,c,z]
    constructor
    . linarith only [mul_nonneg (sq_nonneg (a-b)) (f 0).property.1,
        mul_nonneg (sq_nonneg (a+b)) (f 3).property.1]
    . linarith only [mul_le_of_le_one_right (sq_nonneg (a-b)) (f 0).property.2,
        mul_le_of_le_one_right (sq_nonneg (a+b)) (f 3).property.2]
  refine Exists.intro (Effect.mk g z valid) ?_
  intro v s
  cases s
  . simp [yes,mean,view,vacuum,model,q,Fin.sum_univ_succ,g,c]
    ring
  . rw [eval_yes]
    simp [mean,view,Fin.sum_univ_succ,z,g,c]
    ring

def MatchesEffects (v w : Prob) (e : Real) : Prop :=
  forall E, Exists fun F => forall s, |yes v F s - yes w E s| <= e

variable (v w : Prob) (e : Real)

/-- The event accepting the difference mode and 10 has vacuum probability
one half. The coefficient on the vacuum constraint is 1-v.val. -/
theorem necessary (h : MatchesEffects v w e) :
    0 <= e /\ (w.val-v.val)/4 <= (2-v.val)*e := by
  cases implement absent
  rename_i E hE
  cases h E
  rename_i F hF
  cases readout F
  rename_i g hg
  have a := hF false
  have b := hF true
  refine And.intro ((abs_nonneg _).trans a) ?_
  rw [hE, <- hg] at a b
  simp [mean,view,Fin.sum_univ_succ,absent,lo,hi] at a b
  linarith only [(abs_le.mp b).1,
    mul_le_mul_of_nonneg_left (abs_le.mp a).2 (sub_nonneg.mpr v.property.2),
    mul_nonneg (sub_nonneg.mpr v.property.2) (g 1).property.1,
    mul_le_of_le_one_right v.property.1 (g 0).property.2,
    mul_le_of_le_one_right (add_nonneg zero_le_one v.property.1) (g 2).property.2]

private def swapLaw (a b : Prob) (i : Fin 4) : Law (Fin 4) where
  mass := ![![1-a.val,0,0,a.val],![0,1,0,0],![0,0,1,0],![b.val,0,0,1-b.val]] i
  pos j := by fin_cases i <;> fin_cases j <;> simp <;> linarith [a.property,b.property]
  total := by fin_cases i <;> simp [Fin.sum_univ_succ]

private theorem sufficient (a b : Prob) (h : |(b.val-a.val)/4| <= e)
    (k : |(v.val-w.val+(1-v.val)*b.val-(1+v.val)*a.val)/4| <= e) :
    Simulates (view v) (view w) e := by
  refine Exists.intro (swapLaw a b) ?_
  intro s f
  let d := if s then (v.val-w.val+(1-v.val)*b.val-(1+v.val)*a.val)/4 else (b.val-a.val)/4
  have eq : mean (view v s) (pull (swapLaw a b) f) - mean (view w s) f =
      d*((f 0).val-(f 3).val) := by
    cases s <;> simp [mean,view,pull,swapLaw,Fin.sum_univ_succ,d] <;> ring
  rw [eq,abs_mul]
  have bound : |(f 0).val-(f 3).val| <= 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(f 0).property,(f 3).property]
  apply (mul_le_of_le_one_right (abs_nonneg _) bound).trans
  cases s
  . exact h
  . exact k

def cost := max 0 ((w.val-v.val)/4/(2-v.val))

theorem kernel (bound : cost v w <= e) : Simulates (view v) (view w) e := by
  have he := (max_le_iff.mp bound).1
  rcases le_or_gt v.val w.val with h|h
  . have hp : 0 < 2-v.val := by linarith [v.property.2]
    let b : Prob := Subtype.mk ((w.val-v.val)/(2-v.val))
      (And.intro (div_nonneg (sub_nonneg.mpr h) hp.le)
        ((div_le_one hp).mpr (by linarith [w.property.2])))
    have k : b.val/4 <= e := by
      change (w.val-v.val)/(2-v.val)/4 <= e
      rw [div_right_comm]
      exact (max_le_iff.mp bound).2
    have eq : (2-v.val)*b.val = w.val-v.val := by dsimp [b]; field_simp
    apply sufficient v w e lo b
    . simp only [lo,sub_zero,abs_of_nonneg (div_nonneg b.property.1 (by norm_num : (0 : Real) <= 4))]
      exact k
    . simp only [lo,mul_zero,sub_zero]
      apply abs_le.mpr
      constructor <;> linarith only [eq,k,he,b.property.1]
  . have hp : 0 < 2*v.val := by linarith [w.property.1]
    have hv : 0 < v.val := by linarith
    let a : Prob := Subtype.mk ((v.val-w.val)/(2*v.val))
      (And.intro (div_nonneg (sub_nonneg.mpr h.le) hp.le)
        ((div_le_one hp).mpr (by linarith [w.property.1])))
    have eq : 2*v.val*a.val = v.val-w.val := by dsimp [a]; field_simp
    apply sufficient v w e a a
    . simpa using he
    . rw [show v.val-w.val+(1-v.val)*a.val-(1+v.val)*a.val = 0 by linarith only [eq]]
      simpa using he

private theorem from_kernel (h : Simulates (view v) (view w) e) : MatchesEffects v w e := by
  intro E
  cases h
  rename_i K hK
  cases readout E
  rename_i f hf
  cases implement (pull K f)
  rename_i F hF
  refine Exists.intro F (fun s => ?_)
  rw [hF, <- hf]
  exact hK s f

/-- Each binary effect may use its own simulator, fixed across the two states. -/
theorem sharp : MatchesEffects v w e <-> cost v w <= e := by
  constructor
  . intro h
    have r := necessary v w e h
    apply max_le r.1
    have hp : 0 < 2-v.val := by linarith [v.property.2]
    apply le_of_mul_le_mul_right _ hp
    have iden : (w.val-v.val)/4/(2-v.val)*(2-v.val) = (w.val-v.val)/4 := by field_simp
    rw [iden]
    linarith only [r.2]
  intro bound
  exact from_kernel v w e (kernel v w e bound)

/-- Requiring a single kernel before choosing the test costs nothing extra. -/
theorem common_kernel : MatchesEffects v w e <-> Simulates (view v) (view w) e := by
  exact Iff.intro (fun h => kernel v w e ((sharp v w e).mp h)) (from_kernel v w e)

theorem exact_iff : MatchesEffects v w 0 <-> w.val <= v.val := by
  constructor
  . intro h
    linarith only [(necessary v w 0 h).2]
  intro h
  rw [sharp]
  exact max_le le_rfl (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num))
    (by linarith [v.property.2]))

theorem half_to_full (p : Prob) (h : p.val = 1/2) :
    MatchesEffects p hi e <-> 1/12 <= e := by
  rw [sharp]
  norm_num [cost,hi,h]

theorem equal_prior_shortfall (p : Prob) (h : p.val = 1/2) :
    (best model hi - best model p)/2 = 1/16 /\
    Not (MatchesEffects p hi ((best model hi - best model p)/2)) := by
  rw [half_to_full _ p h,balanced model hi rfl rfl,balanced model p rfl rfl]
  norm_num [h,hi]

end Observer.CoherenceCost
