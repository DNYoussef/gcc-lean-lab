import Translation
import Mathlib.Analysis.LocallyConvex.Separation

/-! A finite binary-output randomization criterion. Signed state weights
generalize the two endpoint payoffs in Translation.decision. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Comparison
open Translation DualReading

variable {X S : Type} [Fintype X] (A : S -> Law X) (b : S -> Prob) (e : Real)

/-- A binary target needs just one common randomized decision. -/
theorem one_test :
    Simulates A (fun s => binaryLaw (b s)) e <->
    Exists fun g : X -> Prob => forall s, |mean (A s) g - (b s).val| <= e := by
  constructor
  . intro h
    cases h
    rename_i K hk
    let f (i : Bool) := if i then hi else lo
    refine Exists.intro (pull K f) (fun s => ?_)
    have eq : mean (binaryLaw (b s)) f = (b s).val := by
      simp [mean,binaryLaw,f,hi,lo]
    simpa only [eq] using hk s f
  intro h
  cases h
  rename_i g hg
  refine Exists.intro (fun x => binaryLaw (g x)) (fun s f => ?_)
  have eq : mean (A s) (pull (fun x => binaryLaw (g x)) f) -
      mean (binaryLaw (b s)) f =
      (mean (A s) g - (b s).val) * ((f true).val - (f false).val) := by
    have aux : mean (A s) (pull (fun x => binaryLaw (g x)) f) =
        mean (A s) g * ((f true).val - (f false).val) + (f false).val := by
      conv_rhs => rhs; rw [<- one_mul (f false).val]; lhs; rw [<- (A s).total]
      unfold mean
      rw [Finset.sum_mul,Finset.sum_mul, <- Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp [pull,mean,binaryLaw]
      ring
    rw [aux]
    simp [mean,binaryLaw]
    ring
  rw [eq,abs_mul]
  have hdiff : |(f true).val - (f false).val| <= 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(f true).property,(f false).property]
  exact (mul_le_of_le_one_right (abs_nonneg _) hdiff).trans (hg s)

variable [Fintype S]

private def rates : LinearMap (RingHom.id Real) (X -> Real) (S -> Real) where
  toFun g s := Finset.univ.sum (fun x => (A s).mass x * g x)
  map_add' g h := by funext s; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r g := by
    funext s
    simp [Finset.mul_sum,mul_left_comm]

/-- Each signed payoff may use a different test. The conclusion supplies
one kernel simultaneously for all states and all output tests. -/
theorem converse (he : 0 <= e) :
    Simulates A (fun s => binaryLaw (b s)) e <->
    forall c : S -> Real, Exists fun g : X -> Prob =>
      Finset.univ.sum (fun s => c s * (b s).val) <=
      Finset.univ.sum (fun s => c s * mean (A s) g + |c s| * e) := by
  classical
  rw [one_test]
  constructor
  . intro h c
    cases h
    rename_i g hg
    refine Exists.intro g (Finset.sum_le_sum (fun s _ => ?_))
    have val := mul_le_mul_of_nonneg_left (hg s) (abs_nonneg (c s))
    rw [<- abs_mul] at val
    linarith only [(abs_le.mp val).1]
  intro h
  let cube := Set.Icc (0 : X -> Real) 1
  let box := Set.Icc (fun s => (b s).val - e) (fun s => (b s).val + e)
  let attainable := Set.image (rates A) cube
  have compact : IsCompact attainable := by
    apply isCompact_Icc.image
    change Continuous (fun (g : X -> Real) s => Finset.univ.sum (fun x => (A s).mass x * g x))
    fun_prop
  have convex : Convex Real attainable := (convex_Icc _ _).linear_image (rates A)
  by_contra fail
  have disj : Disjoint attainable box := by
    apply Set.disjoint_left.mpr
    intro v hv hb
    cases hv
    rename_i r hr
    cases hr
    rename_i hr eq
    subst v
    apply fail
    refine Exists.intro (fun x => Subtype.mk (r x) (And.intro (hr.1 x) (hr.2 x))) ?_
    intro s
    change |rates A r s - (b s).val| <= e
    apply abs_le.mpr
    constructor <;> linarith only [hb.1 s, hb.2 s]
  cases geometric_hahn_banach_compact_closed convex compact
      (show Convex Real box from convex_Icc _ _) isClosed_Icc disj
  rename_i F sep
  cases sep
  rename_i u sep
  cases sep
  rename_i v sep
  let c := fun i : S => F (fun j => if i = j then 1 else 0)
  have expand (z : S -> Real) : F z = Finset.univ.sum (fun s => c s * z s) := by
    simpa only [c,ContinuousLinearMap.coe_coe,smul_eq_mul,mul_comm] using
      (LinearMap.pi_apply_eq_sum_univ F.toLinearMap z)
  cases h c
  rename_i g hg
  let y (s : S) := if 0 <= c s then (b s).val - e else (b s).val + e
  have hy : Membership.mem box y := by
    constructor <;> intro s <;> dsimp [y] <;> split <;> linarith
  have hg' : Membership.mem attainable (rates A fun x => (g x).val) :=
    Set.mem_image_of_mem _ (And.intro (fun x => (g x).property.1) (fun x => (g x).property.2))
  have strict := (sep.1 _ hg').trans (sep.2.1.trans (sep.2.2 _ hy))
  rw [expand,expand] at strict
  have eq (s : S) : c s * y s = c s * (b s).val - |c s| * e := by
    unfold y
    split
    . rename_i pos; rw [abs_of_nonneg pos]; ring
    . rename_i neg; rw [abs_of_neg (lt_of_not_ge neg)]; ring
  simp_rw [eq, Finset.sum_sub_distrib] at strict
  rw [Finset.sum_add_distrib] at hg
  exact (not_le_of_gt strict) (sub_le_iff_le_add.mpr hg)

end Observer.Comparison
