import UnifiedProbe
import ReportRecovery

/-! Scalar recovery with one unknown additive reference, bounded errors,
visible erasures and unmarked replacements. The reference is applied to
the calibrated expectation, never to an individual binary outcome. -/
set_option autoImplicit false
noncomputable section
namespace Observer.DamagedProbe
open Observer.DualReading Observer.UnifiedProbe Observer.Arrivals Finset
variable {I P : Type} [Fintype I] [DecidableEq I]

def shifted (x : Prob -> I -> Real) (w : Prod Prob Real) (i : I) :=
  x w.1 i + w.2

/-- One decoder for all possible parameters, references and faults.
Only the erasure mask and the reported values are supplied to it. -/
def Decodes (x : Prob -> I -> Real) (err : I -> Real) (e t : Nat) (r : Real) :=
  Exists fun read : Prod (Finset I) (I -> Real) -> Real =>
    forall w y, Recovery.report univ (shifted x) err e t w y ->
      abs (w.1.val - read y) <= r

/-- All large surviving sets contain a resolving pair. -/
def Survives (g err : I -> Real) (m : Nat) (r : Real) :=
  forall S : Finset I, Fintype.card I <= S.card + m ->
    Exists fun i => Exists fun j => Membership.mem S i /\ Membership.mem S j /\
      0 < g i - g j /\ err i + err j <= r * (g i - g j)

theorem survivor_iff (x : Prob -> I -> Real) (g err : I -> Real)
    (e t : Nat) (r : Real) (he : forall i, 0 <= err i) (hr : 0 <= r)
    (resp : forall u v i, x u i - x v i = (u.val - v.val)*g i) :
    Decodes x err e t r <-> 1 <= 2*r \/ Survives g err (e+2*t) r := by
  by_cases half : 1 <= 2*r
  . refine iff_of_true (Exists.intro (fun _ => 1/2) ?_) (Or.inl half)
    intro w _ _
    apply abs_le.mpr
    constructor <;> linarith only [w.1.property, half]
  rw [or_iff_right half]
  constructor
  . intro dec S large
    cases dec; rename_i read ok
    let z (p : Prob) (i : S) := x p i.val
    have fine := finite_iff z Subtype.val (fun i => err i.val) (fun i => g i.val)
      r 1 (fun i => he i.val) hr (lt_of_not_ge half)
      (fun d l h => Exists.intro (Subtype.mk d (And.intro l h))
        (Exists.intro (Subtype.mk 0 (by norm_num)) (sub_zero d)))
      (fun u v i => resp u v i.val)
    suffices good : Good (fun i : S => g i.val) (fun i => err i.val) r by
      cases good; rename_i i hi
      cases hi; rename_i j h
      exact Exists.intro i.val (Exists.intro j.val (And.intro i.property (And.intro j.property h)))
    apply fine.mp
    rw [radius_iff]
    intro u v coll
    cases coll; rename_i y hy
    cases hy.1; rename_i a ha
    cases hy.2; rename_i b hb
    let A := separated univ (shifted x (u,a)) (shifted x (v,b)) err
    have cap : A.card <= e+2*t := by
      have sub : Subset A (univ \ S) := by
        intro i hi
        refine mem_sdiff.mpr (And.intro (mem_univ _) ?_)
        intro mem
        have sep := (mem_filter.mp hi).2
        have l := abs_le.mp (ha (Subtype.mk i mem))
        have h := abs_le.mp (hb (Subtype.mk i mem))
        dsimp [z, shifted] at sep l h
        apply sep.not_ge
        apply abs_le.mpr
        constructor <;> linarith only [l,h]
      have size := card_sdiff_add_card_eq_card (subset_univ S)
      rw [card_univ] at size
      exact le_trans (card_le_card sub) (by omega)
    cases (Recovery.collision univ (shifted x) err e t he (u,a) (v,b)).mpr cap
    rename_i q h
    have l := abs_le.mp (ok (u,a) q h.1)
    have j := abs_le.mp (ok (v,b) q h.2)
    dsimp at l j
    linarith only [l,j]
  intro good
  let fit := Recovery.report univ (shifted x) err e t
  have gap (u v : Prod Prob Real) (y) (hu : fit u y) (hv : fit v y) :
      u.1.val - v.1.val <= 2*r := by
    let A := separated univ (shifted x u) (shifted x v) err
    have cap : A.card <= e+2*t :=
      (Recovery.collision univ (shifted x) err e t he u v).mp (Exists.intro y (And.intro hu hv))
    have size := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ] at size
    cases good (univ \ A) (by omega); rename_i i h
    cases h; rename_i j hj
    have pos := hj.2.2.1
    have le := hj.2.2.2
    have bound (k) (hk : Membership.mem (univ \ A) k) :
        abs ((u.1.val - v.1.val)*g k + (u.2 - v.2)) <= 2*err k := by
      rw [<- resp, sub_add_sub_comm]
      exact le_of_not_gt (fun h => (mem_sdiff.mp hk).2 (mem_filter.mpr (And.intro (mem_univ _) h)))
    apply le_of_mul_le_mul_right _ pos
    linarith only [abs_le.mp (bound i hj.1),abs_le.mp (bound j hj.2.1),le]
  let possible (y) := Set.range (fun u : {u // fit u y} => u.val.1.val)
  refine Exists.intro (fun y => sSup (possible y) - r) ?_
  intro v y hv
  have mem : Membership.mem (possible y) v.1.val := Set.mem_range_self (Subtype.mk v hv)
  have upper : Membership.mem (upperBounds (possible y)) (v.1.val + 2*r) := by
    intro w hw
    cases hw; rename_i u eq
    subst w
    exact sub_le_iff_le_add'.mp (gap u.val v y u.property hv)
  have lo := le_csSup (s := possible y) (Exists.intro _ upper) mem
  have hi := csSup_le (s := possible y) (Exists.intro _ mem) upper
  apply abs_le.mpr
  constructor <;> linarith only [lo,hi]

omit [DecidableEq I] in
/-- Peel off at most d columns near the smallest scaled gain at each step. -/
private theorem spacing (g : I -> Real) (m d : Nat) (s r : Real)
    (count : Fintype.card I = d+1+m) (hr : 0 <= r)
    (bounds : forall i, -1 <= g i /\ g i <= 1)
    (good : Survives g (fun _ => s) m r)
    (k : Nat) (S : Finset I) (size : k*d < S.card)
    (l : Real) (lower : forall i, Membership.mem S i -> l <= r*g i) :
    l + 2*s*k <= r := by
  induction k generalizing S l with
  | zero =>
    cases card_pos.mp (show 0 < S.card by simpa using size)
    rename_i i hi
    simpa using le_trans (lower i hi) (mul_le_of_le_one_right hr (bounds i).2)
  | succ k ih =>
    rw [Nat.succ_mul] at size
    cases exists_min_image S (fun i => r*g i) (card_pos.mp (by omega))
    rename_i a ha
    let close (i : I) := r*g i < r*g a + 2*s
    have few : (S.filter close).card <= d := by
      by_contra! large
      cases good (S.filter close) (by omega); rename_i i h
      cases h; rename_i j pair
      have ci := (mem_filter.mp pair.1).2
      unfold close at ci
      linarith only [ci, ha.2 j (mem_filter.mp pair.2.1).1, pair.2.2.2]
    have total := card_filter_add_card_filter_not (s := S) close
    have step := ih (S.filter (fun i => Not (close i))) (by omega) (r*g a + 2*s)
      (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
    push_cast
    linarith only [step, lower a ha.1]

variable {n : Nat}

/-- A block of d slots has one gain level. Any d+1 slots span two levels. -/
private theorem levels (d : Nat) (hd : 0 < d) (S : Finset (Fin n)) (big : d < S.card) :
    Exists fun i => Exists fun j => Membership.mem S i /\ Membership.mem S j /\
      j.val / d < i.val / d := by
  by_contra none
  have le (i j : Fin n) (hi : Membership.mem S i) (hj : Membership.mem S j) :
      i.val / d <= j.val / d :=
    le_of_not_gt (fun h => none (Exists.intro i (Exists.intro j
      (And.intro hi (And.intro hj h)))))
  have cap : S.card <= (univ : Finset (Fin d)).card := by
    apply card_le_card_of_injOn (fun i => Fin.mk (i.val % d) (Nat.mod_lt _ hd))
      (fun _ _ => mem_univ _)
    intro i hi j hj eq
    have same := le_antisymm (le i j hi hj) (le j i hj hi)
    have rem := congrArg Fin.val eq
    apply Fin.ext
    calc
      i.val = d*(i.val/d) + i.val%d := (Nat.div_add_mod _ _).symm
      _ = d*(j.val/d) + j.val%d := by rw [same]; exact congrArg (fun v => d*(j.val/d) + v) rem
      _ = j.val := Nat.div_add_mod _ _
  simp only [card_univ,Fintype.card_fin] at cap
  omega

def Feasible (design : (Prob -> I -> Real) -> Prop) (s : Real) (e t : Nat) (r : Real) :=
  Exists fun x => design x /\ Decodes x (fun _ => s) e t r

/-- For each effect, the gain is the difference of its two endpoint probabilities. -/
theorem quantum_iff (F : I -> Binary) (x : Prob -> I -> Real)
    (hx : forall (D : Fiber) i, Matrix.trace (D.val * (F i).val) = x (parameter D) i)
    (err : I -> Real) (e t : Nat) (r : Real) (he : forall i, 0 <= err i) (hr : 0 <= r) :
    Decodes x err e t r <-> 1 <= 2*r \/
      Survives (fun i => (endpoint (F i) true).val - (endpoint (F i) false).val)
        err (e+2*t) r := by
  apply survivor_iff _ _ _ _ _ _ he hr
  intro u v i
  have eq (p : Prob) := hx (state p) i
  simp only [expectation, parameter_state, response] at eq
  rw [<- eq u, <- eq v]
  ring

open Observer.Gravity

theorem gravity_iff (T : P -> SymForm) (c L width : Real) (hw : 0 < width)
    (a : I -> Probe P) (x : Prob -> I -> Real)
    (hx : forall (p : Prob) R, Solves R T c (L + width*p.val) ->
      forall i, calibrated T c L width R (a i) = x p i)
    (err : I -> Real) (e t : Nat) (r : Real) (he : forall i, 0 <= err i) (hr : 0 <= r) :
    Decodes x err e t r <-> 1 <= 2*r \/
      Survives (fun i => weight (a i).setting) err (e+2*t) r := by
  apply survivor_iff _ _ _ _ _ _ he hr
  intro u v i
  have eq (p : Prob) : x p i = response (high (a i)) (a i).low p := by
    cases realize T c (L + width*p.val); rename_i R sol
    exact (hx p R sol i).symm.trans (contraction T c L width hw p sol (a i))
  rw [eq u, eq v]
  dsimp [response, high]
  ring

/-- With n slots and at least two required in common, write d+1 for
the minimum common count. The smallest feasible radius is the lesser
of one half and s times floor((n-1)/d). Otherwise it is one half. -/
theorem quantum_optimum (n e t : Nat) (s r : Real) (hs : 0 <= s) (hr : 0 <= r) :
    Feasible (QuantumTable (I := Fin n)) s e t r <->
      1 <= 2*r \/ (e+2*t+2 <= n /\ s * ((n-1)/(n-(e+2*t+1)) : Nat) <= r) := by
  let m := e+2*t
  let d := n-(m+1)
  let k := (n-1)/d
  constructor
  . intro ex
    cases ex; rename_i x hx
    cases hx.1; rename_i F hF
    let g := fun i => (endpoint (F i) true).val - (endpoint (F i) false).val
    have either := (quantum_iff F x hF _ e t r (fun _ => hs) hr).mp hx.2
    cases either with
    | inl h => exact Or.inl h
    | inr good =>
      have enough : m+2 <= n := by
        by_contra! small
        by_cases hn : 0 < n
        . let a := Fin.mk 0 hn
          cases good {a} (by simp only [Fintype.card_fin, card_singleton]; omega)
          rename_i i hi
          cases hi; rename_i j hj
          have eq := (mem_singleton.mp hj.1).trans (mem_singleton.mp hj.2.1).symm
          have pos := hj.2.2.1
          rw [eq,sub_self] at pos
          exact lt_irrefl _ pos
        cases good ({} : Finset (Fin n)) (by simp only [Fintype.card_fin,card_empty]; omega)
        rename_i i _
        exact hn (Nat.zero_lt_of_lt i.isLt)
      refine Or.inr (And.intro enough ?_)
      have count : Fintype.card (Fin n) = d+1+m := by rw [Fintype.card_fin]; omega
      have bounds (i) : -1 <= g i /\ g i <= 1 := by
        unfold g
        constructor <;> linarith only [(endpoint (F i) true).property,(endpoint (F i) false).property]
      have size : k*d < (univ : Finset (Fin n)).card := by
        rw [card_univ,Fintype.card_fin]
        exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
      have step := spacing g m d s r count hr bounds good k univ size (-r)
        (fun i _ => by simpa using mul_le_mul_of_nonneg_left (bounds i).1 hr)
      change s*k <= r
      linarith only [step]
  intro feasible
  have design (q : Fin n -> Prob) :
      QuantumTable (fun p i => response (q i)
        (Subtype.mk (1-(q i).val) (by constructor <;> linarith [(q i).property])) p) := by
    let b : Fin n -> Prob := fun i =>
      Subtype.mk (1-(q i).val) (by constructor <;> linarith [(q i).property])
    refine Exists.intro (fun i => binary (q i) (b i)) ?_
    intro D i
    rw [expectation,(binary_endpoints (q i) (b i)).1,(binary_endpoints (q i) (b i)).2]
  cases feasible with
  | inl half =>
    refine Exists.intro _ (And.intro (design (fun _ => Subtype.mk 0 (by norm_num)))
      (Exists.intro (fun _ => 1/2) ?_))
    intro w _ _
    apply abs_le.mpr
    constructor <;> linarith only [w.1.property,half]
  | inr h =>
    have hd : 0 < d := by omega
    have hk : 0 < k := (Nat.div_pos (by omega) hd)
    have pos : (0 : Real) < k := by exact_mod_cast hk
    let q : Fin n -> Prob := fun i => Subtype.mk ((i.val/d : Nat) / (k : Real)) (by
      refine And.intro (by positivity) ((div_le_one pos).mpr ?_)
      exact_mod_cast Nat.div_le_div_right (show i.val <= n-1 by omega))
    refine Exists.intro _ (And.intro (design q) ?_)
    apply (survivor_iff _ (fun i => 2*(q i).val-1) _ _ _ _ (fun _ => hs) hr
      (by intros; dsimp [response]; ring)).mpr
    right
    intro S size
    rw [Fintype.card_fin] at size
    cases levels d hd S (by omega); rename_i i hi
    cases hi; rename_i j pair
    refine Exists.intro i (Exists.intro j (And.intro pair.1 (And.intro pair.2.1 ?_)))
    have diff : (j.val/d : Nat) + (1 : Real) <= (i.val/d : Nat) := by
      exact_mod_cast Nat.succ_le_of_lt pair.2.2
    have limit : s*k <= r := h.2
    dsimp only [q]
    constructor
    . field_simp
      linarith only [diff]
    field_simp
    linarith only [limit,mul_le_mul_of_nonneg_left diff hr]

theorem gravity_optimum (T : P -> SymForm) (c L width : Real) (hw : 0 < width)
    (point : P) (n e t : Nat) (s r : Real) (hs : 0 <= s) (hr : 0 <= r) :
    Feasible (GravityTable (I := Fin n) T c L width) s e t r <->
      1 <= 2*r \/ (e+2*t+2 <= n /\ s * ((n-1)/(n-(e+2*t+1)) : Nat) <= r) := by
  rw [<- quantum_optimum n e t s r hs hr]
  unfold Feasible
  simp only [same_tables T c L width point hw]

end Observer.DamagedProbe
