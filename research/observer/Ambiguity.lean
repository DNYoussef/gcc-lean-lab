import Discovery.Protocol
import Pulse
import GravityNetwork
import GlobalRecovery
import Discovery.Calibration
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact evidence, arbitrary relabelings and available calibrations.
Relabelings need not be physically implementable transformations. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Ambiguity
open Recovery

/-- An exact decoder exists precisely when every record-preserving
permutation also preserves the requested answer. -/
theorem invariant {X R Y : Type} [Nonempty Y] (o : X -> R) (t : X -> Y) :
    Recovers (fun x r => o x = r) t <->
      forall e : Equiv X X, (forall x, o (e x) = o x) -> forall x, t (e x) = t x := by
  classical
  rw [unique_iff]
  constructor
  . intro h e he x
    exact h (o x) _ _ (he x) rfl
  intro h r a b ha hb
  have keep : forall x, o (Equiv.swap a b x) = o x := by
    intro x
    by_cases h1 : x = a
    . rw [h1, Equiv.swap_apply_left, ha, hb]
    by_cases h2 : x = b
    . rw [h2, Equiv.swap_apply_right, ha, hb]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simpa only [Equiv.swap_apply_right] using h _ keep b

variable {V W Y Z : Type} [AddCommGroup V] [Module Real V]
  [AddCommGroup W] [Module Real W] [AddCommGroup Y] [Module Real Y]
  [AddCommGroup Z] [Module Real Z]
abbrev Lin := LinearMap (RingHom.id Real)

def enough (o : Lin V W) (t : Lin V Y) (c : Lin V Z) :=
  Recovers (fun x r => (o x, c x) = r) t

/-- The actual sensor must detect every invisible difference that
changes the answer. This test also works for a restricted sensor menu. -/
theorem test (o : Lin V W) (t : Lin V Y) (c : Lin V Z) :
    enough o t c <-> forall d, o d = 0 -> c d = 0 -> t d = 0 := by
  unfold enough
  rw [unique_iff]
  constructor
  . intro h d ho hc
    simpa using h (0,0) d 0 (by simp [ho,hc]) (by simp)
  intro h r x y hx hy
  have eq := Prod.mk.inj (hx.trans hy.symm)
  apply sub_eq_zero.mp
  rw [<- map_sub]
  exact h _ (by rw [map_sub, eq.1, sub_self]) (by rw [map_sub, eq.2, sub_self])

variable [FiniteDimensional Real V]

/-- Count only the invisible directions that affect the target. -/
def deficit (o : Lin V W) (t : Lin V Y) :=
  Module.finrank Real (LinearMap.range (t.comp o.ker.subtype))

theorem lower (o : Lin V W) (t : Lin V Y) {n : Nat}
    (c : Lin V (Fin n -> Real)) (ok : enough o t c) : deficit o t <= n := by
  let a := t.comp o.ker.subtype
  let b := c.comp o.ker.subtype
  have sub : b.ker <= a.ker := by
    intro d hd
    exact (test o t c).mp ok d.val d.property hd
  have le := Submodule.finrank_mono sub
  have bound := b.range.finrank_le
  rw [Module.finrank_fin_fun] at bound
  have ea := a.finrank_range_add_finrank_ker
  have eb := b.finrank_range_add_finrank_ker
  change Module.finrank Real a.range <= n
  omega

/-- With unrestricted linear sensors the lower bound is attained.
Project target values onto the image of the unobserved subspace. -/
theorem attainable (o : Lin V W) (t : Lin V Y) :
    Exists fun c : Lin V (Fin (deficit o t) -> Real) => enough o t c := by
  let a := t.comp o.ker.subtype
  let s := a.range
  let e := LinearEquiv.ofFinrankEq (R := Real) s (Fin (deficit o t) -> Real)
    (by rw [Module.finrank_fin_fun]; rfl)
  cases LinearMap.exists_leftInverse_of_injective s.subtype s.ker_subtype
  rename_i p hp
  refine Exists.intro (e.toLinearMap.comp (p.comp t)) ((test o t _).mpr ?_)
  intro d hd hc
  let y : s := Subtype.mk (t d) (Exists.intro (Subtype.mk d hd) rfl)
  have left : p (t d) = y := DFunLike.congr_fun hp y
  change e (p (t d)) = 0 at hc
  rw [left] at hc
  exact congrArg Subtype.val (e.injective (hc.trans (map_zero e).symm))


open DualReading UnifiedProbe Discovery.Entropy
variable {P E : Type}

/-- Independent copies at vertices. The comparison channel observes
differences on positive edges. Each vertex also has one calibrated
response, possibly constant. Recovery requires at least one
nonconstant affine response per connected component. -/
theorem anchors_of_edges (a b : E -> P) (w : E -> Real)
    (hi lo : P -> Prob) :
    (forall p q : P -> Prob,
      (forall e, 0 < w e -> (p (a e)).val - (p (b e)).val =
        (q (a e)).val - (q (b e)).val) ->
      (forall i, response (hi i) (lo i) (p i) = response (hi i) (lo i) (q i)) ->
      p = q) <->
    forall i, Exists fun j => Linked a b w i j /\ Ne (hi j) (lo j) := by
  classical
  constructor
  . intro ok i
    by_contra absent
    let one : Prob := Subtype.mk 1 (by norm_num)
    let zero : Prob := Subtype.mk 0 (by norm_num)
    let p := fun j => if Linked a b w i j then one else zero
    have bad : p = (fun _ => zero) := by
      apply ok
      . intro e h
        have path := linked_edge a b w i h
        simp [p,path]
      intro j
      by_cases reach : Linked a b w i j
      . have same : hi j = lo j := by
          by_contra diff
          exact absent (Exists.intro j (And.intro reach diff))
        rw [same,response,response]
        ring
      simp [p,reach]
    have diff := congrArg Subtype.val (congrFun bad i)
    simp [p,show Linked a b w i i from .refl,one,zero] at diff
  intro cover p q edges reads
  let d := fun i => (p i).val - (q i).val
  have step : forall i j, adjacent a b w i j -> d i = d j := by
    intro i j h
    cases h
    rename_i e he
    have eq : d (a e) = d (b e) := by unfold d; linarith [edges e he.1]
    rcases he.2 with h | h
    . rw [h.1,h.2,eq]
    rw [h.1,h.2,eq]
  funext i
  cases cover i
  rename_i j hj
  have seen := reads j
  unfold response at seen
  have dj : d j = 0 := by
    have prod : ((hi j).val - (lo j).val) * d j = 0 := by unfold d; linarith
    exact (mul_eq_zero.mp prod).resolve_left (fun e => hj.2 (Subtype.ext (sub_eq_zero.mp e)))
  have along : d i = d j := by
    have path := hj.1
    clear hj dj seen
    induction path with
    | refl => rfl
    | tail _ edge ih => exact ih.trans (step _ _ edge)
  exact Subtype.ext (sub_eq_zero.mp (along.trans dj))

-- Preserve the named argument hw for callers of the original interface.
set_option linter.unusedVariables false in
/-- Original finite, nonnegative interface. -/
theorem anchors [Fintype E] (a b : E -> P) (w : E -> Real)
    (hw : forall e, 0 <= w e) (hi lo : P -> Prob) :
    (forall p q : P -> Prob,
      (forall e, 0 < w e -> (p (a e)).val - (p (b e)).val =
        (q (a e)).val - (q (b e)).val) ->
      (forall i, response (hi i) (lo i) (p i) = response (hi i) (lo i) (q i)) ->
      p = q) <->
    forall i, Exists fun j => Linked a b w i j /\ Ne (hi j) (lo j) := by
  exact anchors_of_edges a b w hi lo

/-- Every allowed vertex-response table in the preceding theorem is
available in both restricted models. Comparisons are an added input. -/
theorem tables {Q : Type} (pt : Q) (T : Q -> Gravity.SymForm) (k L width : Real)
    (pos : 0 < width) (hi lo : P -> Prob) :
    let f := fun p i => response (hi i) (lo i) p
    QuantumTable f /\ GravityTable T k L width f := by
  dsimp only
  suffices h : QuantumTable (fun p i => response (hi i) (lo i) p) from
    And.intro h ((same_tables T k L width pt pos _).mpr h)
  refine Exists.intro (fun i => binary (hi i) (lo i)) ?_
  intro D i
  rw [expectation, (binary_endpoints _ _).1, (binary_endpoints _ _).2]

open Pulse

/-- A weighted energy calibration distinguishes the full mass-history
ambiguity precisely when it weighs background and input differently. -/
theorem monitor (c d : Real) :
    (forall (b g B G : Real) (p q : Prob), 0 <= b -> 0 <= B -> 0 < g -> 0 < G ->
      mass b g p profile = mass B G q profile ->
      c*b+d*g = c*B+d*G -> p = q) <-> Ne c d := by
  constructor
  . intro ok eq
    have bad := ok 2 1 1 2 (Subtype.mk 0 (by norm_num)) (Subtype.mk 1 (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((history_iff _ _ _ _ _ _).mpr (by norm_num [emitted])) (by rw [eq]; ring)
    have e := congrArg Subtype.val bad
    norm_num at e
  intro ne b g B G p q _ _ pos _ hist mon
  have total := ((history_iff _ _ _ _ _ _).mp hist).1
  have e : (c-d)*(b-B) = 0 := by
    linarith only [mon,congrArg (fun x => d*x) total]
  have bg := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne))
  subst B
  exact (same_background pos hist).2


open Discovery.Ring

/-- Value and two derivatives of the cumulative fraction. -/
def sample (s : Real) := Jet.mk (profile s) (6*s*(1-s)) (6*(1-2*s))

theorem derivatives {s : Real} (lo : 0 < s) (hi : s < 1) :
    HasDerivAt profile (sample s).first s /\
    HasDerivAt (fun u => (sample u).first) (sample s).second s := by
  refine And.intro (pulse_shape lo.le hi.le).1 ?_
  have h := hasDerivAt_id' s
  convert (h.const_mul 6).fun_mul (h.const_sub 1) using 1
  dsimp [sample]
  ring

theorem shape {s : Real} (lo : 0 < s) (hi : s < 1) :
    4 - 6*Jet.index (sample s) = 1/(1-s)^2 := by
  have pos : 0 < 1-s := by linarith
  unfold Jet.index sample profile
  dsimp
  field_simp
  ring

/-- Unknown positive gain and time scale, even different for each
candidate. The invariant identifies phase on the whole open pulse. -/
theorem phase {s t a b c d : Real} (ls : 0 < s) (us : s < 1)
    (lt : 0 < t) (ut : t < 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Jet.index (Jet.scale a b (sample s)) = Jet.index (Jet.scale c d (sample t)) <->
      s = t := by
  rw [Jet.scale_index _ ha hb, Jet.scale_index _ hc hd]
  constructor
  . intro eq
    have h := shape ls us
    rw [eq,shape lt ut] at h
    have hx : 0 < 1-s := by linarith
    have hy : 0 < 1-t := by linarith
    field_simp at h
    nlinarith
  intro h
  rw [h]

/-- On the rising-luminosity half the old positive-jet noise theorem
gives both necessity and sufficiency, including equality at contact. -/
theorem noisy_phase {s t e : Real} (lo : 0 < s) (ord : s <= t)
    (hi : t < 1/2) (he : 0 <= e) (lt : e < 1) :
    Jet.Ambiguous e (sample t) (sample s) <->
    4-1/(1-s)^2 <= Jet.stretch e ^ 4 * (4-1/(1-t)^2) := by
  have pos (u : Real) (l : 0 < u) (h : u < 1/2) : Jet.Positive (sample u) := by
    have a : 0 < 3-2*u := by linarith
    have b : 0 < 1-u := by linarith
    have c : 0 < 1-2*u := by linarith
    dsimp [Jet.Positive,sample,profile]
    exact And.intro (by positivity) (And.intro (by positivity) (by positivity))
  have x := shape lo (by linarith)
  have y := shape (lo.trans_le ord) (by linarith)
  have order : Jet.index (sample t) <= Jet.index (sample s) := by
    have h : 1/(1-s)^2 <= 1/(1-t)^2 := by
      have ht : 0 < 1-t := by linarith
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith
  rw [Jet.ambiguous_iff he lt (pos t (lo.trans_le ord) hi) (pos s lo (by linarith)) order,
      <- x, <- y]
  constructor <;> intro h <;> linarith

theorem noise_example :
    Not (Jet.Ambiguous (2/100) (sample (1/3)) (sample (1/4))) /\
    Jet.Ambiguous (3/100) (sample (1/3)) (sample (1/4)) := by
  have ex (e : Real) := noisy_phase (e := e) (by norm_num : (0:Real) < 1/4)
    (by norm_num : (1:Real)/4 <= 1/3) (by norm_num)
  rw [ex _ (by norm_num : (0:Real) <= 2/100) (by norm_num),
      ex _ (by norm_num : (0:Real) <= 3/100) (by norm_num)]
  norm_num [Jet.stretch]

/-- Repeated trials at a fixed phase. Each good trial may have its
own admissible positive gain and clock scale. At three percent error
a shared record exists for every finite number of repetitions. -/
theorem repeat_test (n e t : Nat) :
    (Discovery.TrialCollision (Jet.Fits (2/100)) (sample (1/3)) (sample (1/4)) n e t <->
      n <= e + 2*t) /\
    Discovery.TrialCollision (Jet.Fits (3/100)) (sample (1/3)) (sample (1/4)) n e t := by
  have test (r : Real) (h : 0 <= r) :
      Discovery.TrialCollision (Jet.Fits r) (sample (1/3)) (sample (1/4)) n e t <->
      n <= e + 2*t \/ Jet.Ambiguous r (sample (1/3)) (sample (1/4)) :=
    Discovery.trial_iff (Exists.intro _ (Discovery.Ring.exact_fit h _))
      (Exists.intro _ (Discovery.Ring.exact_fit h _))
  rw [test _ (by norm_num), test _ (by norm_num)]
  exact And.intro (or_iff_left noise_example.1) (Or.inr noise_example.2)

end Observer.Ambiguity
