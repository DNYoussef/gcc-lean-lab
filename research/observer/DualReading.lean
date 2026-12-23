import PhysicalRecovery
import PhysicalInputs
import Calibration

/-! Sharp scalar estimation with an unknown common instrument offset.
Each report has a separate error bound and one offset shared by all its
settings. Competing explanations may use different offsets. -/
set_option autoImplicit false
noncomputable section
namespace Observer.DualReading
variable {I W : Type}

/-- Intersect closed intervals on the real line, including empty families. -/
private theorem intervals (x e : I -> Real) :
    (Exists fun b : Real => forall i, abs (x i - b) <= e i) <->
    forall i j, x i - x j <= e i + e j := by
  constructor
  . intro ex i j
    cases ex; rename_i b h
    linarith only [(abs_le.mp (h i)).2, (abs_le.mp (h j)).1]
  intro h
  let s := Set.range (fun i => x i - e i)
  have upper (j : I) : Membership.mem (upperBounds s) (x j + e j) := by
    intro a ha
    cases ha; rename_i i hi
    subst a
    linarith only [h i j]
  refine Exists.intro (sSup s) ?_
  intro i
  have mem : Membership.mem s (x i - e i) := Set.mem_range_self i
  have lo := le_csSup (s := s) (Exists.intro _ (upper i)) mem
  have hi := csSup_le (s := s) (Exists.intro _ mem) (upper i)
  exact abs_le.mpr (And.intro (by linarith only [hi]) (by linarith only [lo]))

def Fits (x y e : I -> Real) : Prop :=
  Exists fun b : Real => forall i, abs (y i - x i - b) <= e i

/-- The two candidate signals admit a common report exactly when their
difference can be absorbed by one bias difference and twice the noise. -/
theorem overlap (x z e : I -> Real) :
    (Exists fun y => Fits x y e /\ Fits z y e) <->
    forall i j, (x i - z i) - (x j - z j) <= 2 * (e i + e j) := by
  have test := intervals (fun i => x i - z i) (fun i => 2 * e i)
  simp only [<- mul_add] at test
  rw [<- test]
  constructor
  . intro h
    cases h; rename_i y hy
    cases hy.1; rename_i a ha
    cases hy.2; rename_i b hb
    refine Exists.intro (b-a) ?_
    intro i
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (ha i), abs_le.mp (hb i)]
  intro ex
  cases ex; rename_i b h
  refine Exists.intro (fun i => (x i + z i)/2)
    (And.intro (Exists.intro (-b/2) ?_) (Exists.intro (b/2) ?_))
  all_goals
    intro i
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (h i)]

/-- Worst-case absolute error for a decoder that sees only the report. -/
def Within (x : W -> I -> Real) (target : W -> Real) (e : I -> Real) (r : Real) :=
  Exists fun read : (I -> Real) -> Real =>
    forall w y, Fits (x w) y e -> abs (target w - read y) <= r

/-- A decoder exists iff no pair of possible answers more than twice
the requested radius apart can produce the same record. -/
theorem radius_iff (x : W -> I -> Real) (target : W -> Real) (e : I -> Real)
    (r : Real) :
    Within x target e r <->
    forall u v, (Exists fun y => Fits (x u) y e /\ Fits (x v) y e) ->
      target u - target v <= 2*r := by
  constructor
  . intro ex u v fit
    cases ex; rename_i read h
    cases fit; rename_i y hy
    linarith only [(abs_le.mp (h u y hy.1)).2,(abs_le.mp (h v y hy.2)).1]
  intro h
  have possible (y : I -> Real) := (intervals
    (fun w : {w // Fits (x w) y e} => target w.val) (fun _ => r)).mpr
    (fun u v => by rw [<- two_mul]; exact h _ _ (Exists.intro y
      (And.intro u.property v.property)))
  exact Exists.intro (fun y => Classical.choose (possible y))
    (fun w y hw => Classical.choose_spec (possible y) (Subtype.mk w hw))

/-- A common offset replaces the individual gains by their differences.
The index type may be infinite or empty. -/
theorem affine (x : W -> I -> Real) (target : W -> Real) (e g : I -> Real)
    (r : Real) (response : forall u v i,
      x u i - x v i = (target u - target v) * g i) :
    Within x target e r <->
    forall u v, (forall i j, (target u - target v)*(g i - g j) <= 2*(e i + e j)) ->
      target u - target v <= 2*r := by
  rw [radius_iff]
  simp only [overlap, response, mul_sub]

/-- An ordered pair whose difference resolves the requested radius. -/
def Good (g e : I -> Real) (r : Real) :=
  Exists fun i => Exists fun j => 0 < g i - g j /\ e i + e j <= r * (g i - g j)


/-- Subtract the response of a known reference world from the measured
difference and divide by the gain difference. Only two entries are read. -/
theorem pair_decoder (x : W -> I -> Real) (target : W -> Real) (e g : I -> Real)
    (r : Real) (response : forall u v i, x u i - x v i = (target u - target v)*g i)
    (i j : I) (pos : 0 < g i - g j) (le : e i + e j <= r * (g i - g j))
    (ref w : W) (y : I -> Real) (hy : Fits (x w) y e) :
    abs (target w - (target ref + ((y i - y j) - (x ref i - x ref j))/(g i - g j))) <= r := by
  cases hy; rename_i b hb
  have err := abs_le.mp (hb i)
  have err' := abs_le.mp (hb j)
  have eq : (target w - target ref)*(g i - g j) =
      (x w i - x w j) - (x ref i - x ref j) := by
    rw [mul_sub, <- response, <- response]
    ring
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith only [err, err', eq, le]

/-- For a finite design a single pair must suffice, provided attainable
target gaps fill an interval extending beyond twice the requested error. -/
theorem finite_iff [Fintype I] (x : W -> I -> Real) (target : W -> Real)
    (e g : I -> Real) (r B : Real) (he : forall i, 0 <= e i) (hr : 0 <= r)
    (hb : 2*r < B)
    (gaps : forall d : Real, 0 <= d -> d <= B ->
      Exists fun u => Exists fun v => target u - target v = d)
    (response : forall u v i, x u i - x v i = (target u - target v)*g i) :
    Within x target e r <-> Good g e r := by
  rw [affine x target e g r response]
  constructor
  . intro bound
    by_contra bad
    let lim : Option (Prod I I) -> Real
      | none => B
      | some (i,j) => if 0 < g i - g j then 2*(e i + e j)/(g i - g j) else B
    have above (a) : 2*r < lim a := by
      cases a with
      | none => exact hb
      | some ij =>
        dsimp [lim]
        split
        . rename_i pos
          have lt : r * (g ij.1 - g ij.2) < e ij.1 + e ij.2 :=
            lt_of_not_ge (fun le => bad (Exists.intro _ (Exists.intro _ (And.intro pos le))))
          apply lt_of_mul_lt_mul_right _ pos.le
          field_simp
          linarith only [lt]
        exact hb
    cases Finset.exists_min_image Finset.univ lim Finset.univ_nonempty
    rename_i a hmin
    have ha := hmin.2
    have pos : 0 <= lim a := le_trans (by positivity) (above a).le
    cases gaps (lim a) pos (ha none (Finset.mem_univ _)); rename_i u hu
    cases hu; rename_i v eq
    apply (above a).not_ge
    rw [<- eq]
    apply bound
    intro i j
    rw [eq]
    by_cases gt : 0 < g i - g j
    . have cap := ha (some (i,j)) (Finset.mem_univ _)
      simp only [lim,if_pos gt] at cap
      apply le_trans (mul_le_mul_of_nonneg_right cap gt.le)
      field_simp
      exact le_rfl
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos pos (le_of_not_gt gt))
      (mul_nonneg (by norm_num) (add_nonneg (he i) (he j)))
  intro ok u v all
  cases ok; rename_i i hi
  cases hi; rename_i j hj
  have pos := hj.1
  have le := hj.2
  apply le_of_mul_le_mul_right _ pos
  linarith only [all i j, le]

open Observer.Gravity
variable {P : Type}

/-- All algebraic gravity solutions at fixed source and coupling.
Changing the constant always gives an attainable competing world. -/
theorem gravity [Fintype I] (T : P -> SymForm) (k : Real)
    (a : I -> Setting P) (e : I -> Real) (he : forall i, 0 <= e i)
    (r : Real) (hr : 0 <= r) :
    Within (fun (w : {w : Recovery.Model P // Solves w.1 T k w.2}) i =>
        readAt w.val.1 (a i)) (fun w => w.val.2) e r <->
      Good (fun i => weight (a i)) e r := by
  apply finite_iff _ _ _ _ _ (2*r+1) he hr (by linarith)
  . intro d _ _
    cases realize T k d; rename_i R hR
    cases realize T k 0; rename_i S hS
    exact Exists.intro (Subtype.mk (R,d) hR) (Exists.intro (Subtype.mk (S,0) hS) (sub_zero d))
  intro u v i
  rw [reading u.property,reading v.property]
  ring

open QuantumInfo QuantumInfo.Pair Matrix Observer.Recovery

abbrev Prob := {p : Real // 0 <= p /\ p <= 1}

/-- The real pair mixture has identical product data throughout.
Half the full range is available without readings. Below that, the
difference between two joint contrasts sets the sharp threshold. -/
theorem mixture_iff [Fintype I] (F : I -> PairOp) (e : I -> Real)
    (he : forall i, 0 <= e i) (r : Real) (hr : 0 <= r) :
    Within (fun (p : Prob) i => trace (mixture p.val * F i)) Subtype.val e r <->
      1 <= 2*r \/ Good (fun i => trace (K * F i)/2) e r := by
  by_cases h : 1 <= 2*r
  . refine iff_of_true (Exists.intro (fun _ => 1/2) ?_) (Or.inl h)
    intro p _ _
    exact abs_le.mpr (And.intro (by linarith [p.property]) (by linarith [p.property]))
  rw [or_iff_right h]
  apply finite_iff _ _ _ _ _ 1 he hr (lt_of_not_ge h)
  . intro d l u
    exact Exists.intro (Subtype.mk d (And.intro l u))
      (Exists.intro (Subtype.mk 0 (by norm_num)) (sub_zero d))
  intro u v i
  have a := hidden u.val u.property.1 u.property.2
  have b := hidden v.val v.property.1 v.property.2
  have same : data (mixture u.val) = data (mixture v.val) := a.1.2.2.trans b.1.2.2.symm
  cases discrepancy _ _ a.1.1 b.1.1 (by rw [same]; intros; rfl)
  rename_i c hc
  rw [hc.2, <- a.2, <- b.2, hc.2, joint_response]
  ring

end Observer.DualReading

namespace Observer.Gravity

variable {P W : Type} [AddCommGroup W] [Module Real W]
    {R T : P -> SymForm} {k : Real}
    {div : LinearMap (RingHom.id Real) (Evaluations P) W}
    {grad : LinearMap (RingHom.id Real) (P -> Real) W}

/-- Under the local balances, the gradient of the would-be constant
is exactly the coupled source divergence minus the Bianchi defect. -/
theorem drift (compat : forall f, div (scale f) = grad f)
    (h : forall p, nine (balance (R p) (T p) k)) :
    grad (localTerm R T k) = HSMul.hSMul k (div (field T)) -
      (div (field R) - grad (halfTrace R)) := by
  have eq : scale (localTerm R T k) = HSMul.hSMul k (field T) -
      (field R - scale (halfTrace R)) := by
    funext p t x y z
    have sol := (constant_iff (fun _ : Unit => R p) (fun _ => T p)
      k (localTerm R T k p) (fun _ => h p)).mpr (fun _ => rfl)
    change localTerm R T k p * metric t x y z = k * (T p).q t x y z -
      ((R p).q t x y z - halfTrace R p * metric t x y z)
    exact eq_sub_of_add_eq ((add_comm _ _).trans (sol () t x y z))
  rw [<- compat,eq,map_sub,map_smul,map_sub,compat]

/-- If exactly constant functions have zero gradient, nonzero coupling
and the Bianchi identity make source conservation necessary as well as
sufficient for one global constant. -/
theorem conservation_iff (compat : forall f, div (scale f) = grad f)
    (kernel : forall f, grad f = 0 <-> Exists fun c : Real => forall p, f p = c)
    (bianchi : div (field R) = grad (halfTrace R)) (hk : Ne k 0)
    (h : forall p, nine (balance (R p) (T p) k)) :
    (Exists fun L => Solves R T k L) <-> div (field T) = 0 := by
  simp only [constant_iff _ _ _ _ h, <- kernel, drift compat h, bianchi,
    sub_self, sub_zero, smul_eq_zero, hk, false_or]

end Observer.Gravity

#print axioms Observer.DualReading.pair_decoder
#print axioms Observer.DualReading.finite_iff
#print axioms Observer.DualReading.gravity
#print axioms Observer.DualReading.mixture_iff
#print axioms Observer.Gravity.drift
#print axioms Observer.Gravity.conservation_iff
