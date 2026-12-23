import GravityNetwork
import GlobalRecovery

/-! Squared raw contractions in the algebraic gravity model.
A prescribed gradient leaves one real shift per component. -/
set_option autoImplicit false
noncomputable section
namespace Observer.BalanceData
open Gravity Recovery

variable {P I C W : Type} [AddCommGroup W] [Module Real W]
    (T : P -> SymForm) (k : Real) (u : P -> Real)
    (grad : LinearMap (RingHom.id Real) (P -> Real) W)
    (part : P -> C) (a : I -> Setting P)

/-- The gradient of u is fixed. The additive levels of u are immaterial. -/
def fits (R : P -> SymForm) (r : I -> Real) : Prop :=
  localTests R T k /\ grad (inferred R T k) = grad u /\
  forall i, (readAt R (a i))^2 = r i

def active (p : P) (i : I) : Prop :=
  part (a i).point = part p /\ Ne (weight (a i)) 0

def baseline (s : Setting P) : Real :=
  u s.point + k * sourceAt T s / weight s

theorem contraction {R : P -> SymForm} (h : localTests R T k) (s : Setting P) :
    readAt R s = k * sourceAt T s + inferred R T k s.point * weight s := by
  have sol : Solves (fun _ : Unit => R s.point) (fun _ => T s.point) k
      (inferred R T k s.point) := fun _ => local_equation h s.point
  exact reading sol (Setting.mk () s.t s.x s.y s.z)

theorem normalized {R : P -> SymForm} (h : localTests R T k) (s : Setting P)
    (nz : Ne (weight s) 0) :
    readAt R s / weight s =
      baseline T k u s + (inferred R T k s.point - u s.point) := by
  rw [contraction T k h]
  unfold baseline
  field_simp
  ring

/-- The prescribed gradient is equivalent to a prescribed Bianchi
defect at fixed source. Taking u = 0 and a conserved source gives
the contracted Bianchi identity. -/
theorem balance_iff {R : P -> SymForm} (h : localTests R T k)
    (div : LinearMap (RingHom.id Real) (Evaluations P) W)
    (compat : forall f, div (scale f) = grad f) :
    grad (inferred R T k) = grad u <->
      div (field R) - grad (halfTrace R) = HSMul.hSMul k (div (field T)) - grad u := by
  have eq : field R - scale (halfTrace R) + scale (inferred R T k) =
      HSMul.hSMul k (field T) := by
    funext p t x y z
    exact local_equation h p t x y z
  have e := congrArg div eq
  rw [map_add, map_sub, compat, compat, map_smul] at e
  rw [<- e, eq_sub_iff_add_eq]
  constructor
  . intro same
    rw [same]
  intro same
  exact (add_left_cancel same).symm

variable (kernel : forall f, grad f = 0 <->
    forall p q, part p = part q -> f p = f q)

include kernel in
private theorem shifts (f : P -> Real) :
    grad f = grad u <->
    forall p q, part p = part q -> f p - u p = f q - u q := by
  rw [<- sub_eq_zero, <- map_sub, kernel]
  rfl

include kernel in
/-- Every failed component admits two actual fields reflected about
the same center at every non-null setting. The gap can be arbitrary. -/
theorem reflection (p : P) (b d : Real)
    (same : forall i, active part a p i -> baseline T k u (a i) = b) :
    Exists fun r => Exists fun R => Exists fun S =>
      fits T k u grad a R r /\ fits T k u grad a S r /\
      inferred R T k p - inferred S T k p = 2*d := by
  classical
  let f (x : Real) (q : P) := u q + if part q = part p then x - b else 0
  have g (x : Real) : grad (f x) = grad u := by
    apply (shifts u grad part kernel _).mpr
    intro v w e
    simp [f,e]
  cases realize_inferred T k (f d)
  rename_i R h
  have hR := h.1
  have eR := h.2
  cases realize_inferred T k (f (-d))
  rename_i S hs
  have hS := hs.1
  have eS := hs.2
  refine Exists.intro (fun i => (readAt R (a i))^2) (Exists.intro R (Exists.intro S
    (And.intro (And.intro hR (And.intro (by rw [eR,g]) (fun _ => rfl)))
      (And.intro (And.intro hS (And.intro (by rw [eS,g]) ?_)) ?_))))
  . intro i
    dsimp only
    by_cases nz : weight (a i) = 0
    . rw [contraction T k hS, contraction T k hR, nz, mul_zero, mul_zero]
    by_cases c : part (a i).point = part p
    . apply sq_eq_sq_iff_eq_or_eq_neg.mpr
      right
      apply (div_left_inj' nz).mp
      rw [neg_div, normalized T k u hS _ nz, normalized T k u hR _ nz,
        same i (And.intro c nz), eS, eR]
      simp only [f,if_pos c]
      ring
    rw [contraction T k hS, contraction T k hR, eS, eR]
    simp only [f,if_neg c]
  rw [eR,eS]
  simp [f]
  ring

/-- Difference of two squared normalized readings gives the missing
shift, including its sign, by a single division. -/
def decode (i j : I) (r : I -> Real) : Real :=
  (r i / weight (a i)^2 - r j / weight (a j)^2 -
    (baseline T k u (a i)^2 - baseline T k u (a j)^2)) /
  (2*(baseline T k u (a i) - baseline T k u (a j)))

include kernel in
theorem decode_shift {R : P -> SymForm} {r : I -> Real} (h : fits T k u grad a R r)
    (p : P) (i j : I) (hi : active part a p i) (hj : active part a p j)
    (diff : Ne (baseline T k u (a i)) (baseline T k u (a j))) :
    decode T k u a i j r = inferred R T k p - u p := by
  have shift := (shifts u grad part kernel _).mp h.2.1
  unfold decode
  rw [<- h.2.2 i, <- h.2.2 j, <- div_pow, <- div_pow,
    normalized T k u h.1 _ hi.2, normalized T k u h.1 _ hj.2,
    shift _ _ hi.1, shift _ _ hj.1]
  apply (div_eq_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr diff))).mpr
  ring

include kernel in
/-- Two distinct baselines per represented component suffice.
Repeated baselines and all null settings cannot replace the pair. -/
theorem recovery_iff :
    Recovers (fits T k u grad a) (fun R => (field R, inferred R T k)) <->
    forall p, Exists fun i => Exists fun j =>
      active part a p i /\ active part a p j /\
      Ne (baseline T k u (a i)) (baseline T k u (a j)) := by
  rw [unique_iff]
  constructor
  . intro ok p
    have away (b : Real) : Exists fun i => active part a p i /\ Ne (baseline T k u (a i)) b := by
      by_contra none
      have same (i : I) (hi : active part a p i) : baseline T k u (a i) = b := by
        by_contra ne
        exact none (Exists.intro i (And.intro hi ne))
      cases reflection T k u grad part a kernel p b 1 same
      rename_i r hr
      cases hr
      rename_i R h
      cases h
      rename_i S hs
      have eq := (Prod.mk.inj (ok r R S hs.1 hs.2.1)).2
      have gap := hs.2.2
      rw [eq,sub_self] at gap
      norm_num at gap
    cases away 0
    rename_i i hi
    cases away (baseline T k u (a i))
    rename_i j hj
    exact Exists.intro j (Exists.intro i (And.intro hj.1 (And.intro hi.1 hj.2)))
  intro cover r R S hR hS
  have eq : inferred R T k = inferred S T k := by
    funext p
    cases cover p
    rename_i i hi
    cases hi
    rename_i j hj
    have val := fun X (h : fits T k u grad a X r) =>
      decode_shift T k u grad part a kernel h p i j hj.1 hj.2.1 hj.2.2
    linarith only [val R hR, val S hS]
  refine Prod.ext ?_ eq
  funext p t x y z
  let s := Setting.mk p t x y z
  change readAt R s = readAt S s
  rw [contraction T k hR.1, contraction T k hS.1, eq]

end Observer.BalanceData
