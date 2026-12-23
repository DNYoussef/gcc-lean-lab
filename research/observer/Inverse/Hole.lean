import Inverse.Price
import Inverse.Intrinsic

/-! Mod-two filling of a specific cycle in two four-site Rips complexes. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Hole
open Observer.Optimum Observer.Intrinsic Observer.CausalCost Observer.Loop

abbrev Site := Prod Bool Bool
def a : Site := (false,false)
def b : Site := (true,false)
def c : Site := (false,true)
def d : Site := (true,true)

def unit := Optimum.hidden a b 1
def square (x y : Site) : Real := if x = y then 0 else if x.1 = y.1 then 2 else 1

theorem metrics : MetricTable unit /\ MetricTable square := by
  have h := hidden_minimum a b (v := 1) le_rfl (by norm_num)
  constructor
  . exact MetricTable.mk h.1 (fun x y ne => zero_lt_one.trans_le (h.2.1 x y ne))
      h.2.2.1 h.2.2.2.1
  have low (x y) (ne : Ne x y) : 1 <= square x y := by
    unfold square
    rw [if_neg ne]
    split <;> norm_num
  constructor
  . intro x
    simp [square]
  . exact fun x y ne => zero_lt_one.trans_le (low x y ne)
  . intro x y
    simp only [square,eq_comm]
  . intro x y z
    by_cases h1 : x = y
    . simp [h1,square]
    by_cases h2 : y = z
    . simp [h2,square]
    have top : square x z <= 2 := by unfold square; split_ifs <;> norm_num
    linarith only [top,low x y h1,low y z h2]

/-- The two-hop construction from Optimum.send, which is private. -/
private theorem send {D : Site -> Site -> Real} {x y z r : Site} (a : D x y = 1)
    (b : D r z = 1) (route : r = x \/ r = y) :
    exists P : Plan Site 1 2, P.src = x /\ Local P /\ Reads P y /\ Reads P z /\ cost P D = 2 := by
  let P : Plan Site 1 2 := Plan.mk x ![x,r] ![y,z] (fun p _ => p 0)
  refine Exists.intro P (And.intro rfl (And.intro ?_ (And.intro (Or.inr ?_)
    (And.intro (Or.inr ?_) ?_))))
  . intro i u v ne heard
    fin_cases i
    . exact (ne rfl).elim
    . exact heard 0 (by decide) (route.resolve_left ne).symm
  . intro u v eq
    funext i
    fin_cases i
    exact eq 0 rfl
  . intro u v eq
    funext i
    fin_cases i
    exact eq 1 rfl
  . simp [P, cost, Fin.sum_univ_succ, a,b]
    norm_num

private theorem links : forall x y z : Site, Ne x y -> Ne y z -> Ne z x ->
    (Ne x.1 y.1 /\ Ne x.1 z.1) \/ (Ne x.1 y.1 /\ Ne y.1 z.1) \/
    (Ne x.1 z.1 /\ Ne z.1 y.1) := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private theorem cheap {x y : Site} (h : Ne x.1 y.1) : square x y = 1 := by
  have ne : Ne x y := fun eq => h (congrArg Prod.fst eq)
  simp [square,h,ne]

theorem same_minimum (x y z : Site) (xy : Ne x y) (yz : Ne y z) (zx : Ne z x) :
    minimumTwo unit x y z /\ minimumTwo square x y z := by
  have base := (hidden_minimum a b (v := 1) le_rfl (by norm_num)).2.2.2.2 x y z xy yz zx
  refine And.intro base (And.intro ?_ ?_)
  . intro k P src loc ry rz
    apply (base.1 k P src loc ry rz).trans
    unfold cost
    apply Finset.sum_le_sum
    intro i _
    simp only [Optimum.hidden,square,ite_self]
    split_ifs <;> norm_num
  . rcases links x y z xy yz zx with h|h|h
    . exact send (cheap h.1) (cheap h.2) (Or.inl rfl)
    . exact send (cheap h.1) (cheap h.2) (Or.inr rfl)
    . apply (send (cheap h.1) (cheap h.2) (Or.inr rfl)).elim
      intro P hp
      exact Exists.intro P (And.intro hp.1 (And.intro hp.2.1
        (And.intro hp.2.2.2.1 (And.intro hp.2.2.1 hp.2.2.2.2))))

abbrev Face := Prod Site (Prod Site Site)
def admissible (D : Site -> Site -> Real) (f : Face) : Prop :=
  let (x,y,z) := f
  Ne x y /\ Ne y z /\ Ne z x /\ Rips D 1 {x,y,z}

def boundary (f : Face) : List (Finset Site) :=
  let (x,y,z) := f
  [{x,y},{y,z},{x,z}]

def perimeter : List (Finset Site) := [{a,b},{b,c},{c,d},{a,d}]

/-- Unordered edges are finite sets. Repeated occurrences cancel in pairs. -/
def Fills (D : Site -> Site -> Real) : Prop :=
  exists fs : List Face, (forall f, Membership.mem fs f -> admissible D f) /\
    forall e, (fs.flatMap boundary).count e % 2 = perimeter.count e % 2

theorem cycle :
    (forall v : Site, (perimeter.filter (fun e => decide (Membership.mem e v))).length = 2) /\
    (forall e, Membership.mem perimeter e -> Rips unit 1 e /\ Rips square 1 e) := by
  constructor
  . decide
  . norm_num [perimeter,Rips,or_imp,forall_and,a,b,c,d,unit,Optimum.hidden,square]

private theorem no_face (f : Face) : Not (admissible square f) := by
  intro h
  let x := f.1
  let y := f.2.1
  let z := f.2.2
  change Ne x y /\ Ne y z /\ Ne z x /\ Rips square 1 {x,y,z} at h
  have r := h.2.2.2
  have different (u v : Site) (ne : Ne u v) (l : square u v <= 1) : Ne u.1 v.1 := by
    intro eq
    norm_num [square,ne,eq] at l
  have xy := different x y h.1 (r x (by simp) y (by simp))
  have yz := different y z h.2.1 (r y (by simp) z (by simp))
  have zx := different z x h.2.2.1 (r z (by simp) x (by simp))
  exact (show forall p q r : Bool, Ne p q -> Ne q r -> Ne r p -> False by decide)
    _ _ _ xy yz zx

theorem filling : Fills unit /\ Not (Fills square) := by
  constructor
  . refine Exists.intro [(a,b,c),(a,c,d)] (And.intro ?_ ?_)
    . norm_num [admissible,Rips,or_imp,forall_and,a,b,c,d,unit,Optimum.hidden]
    . intro e
      simp only [List.flatMap_cons,List.flatMap_nil,boundary,perimeter,List.cons_append,
        List.nil_append,List.count_cons]
      omega
  . intro h
    apply h.elim
    intro fs ok
    cases fs with
    | nil =>
      have bad := ok.2 {a,b}
      exact (by decide : Ne (0 : Nat)
        (perimeter.count {a,b} % 2)) bad
    | cons f fs => exact no_face f (ok.1 f (by simp))

end Observer.Hole
