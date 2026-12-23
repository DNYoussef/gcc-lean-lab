import Synergetics.Mite
import Synergetics.RationalSpace
import Resolution

/-! Scoped readings of syn1_02-C29, syn1_06-C52, explainer_04-C23 and syn1_03-C18.
The observables are endpoint distances. Bending forces are not modeled. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Revisit
open Synergetics Synergetics.Mite Synergetics.RationalTrig
open Observer.Arrivals Observer.Resolution

/-- Fix the three reference vertices. -/
def pinned (p : Point) :=
  edgeSq v p = 1 /\ edgeSq w p = 1 /\ edgeSq z p = 1

/-- The three readings have exactly two realizations. -/
theorem mirror_pair (p : Point) :
    pinned p <-> p = apex \/ p = reflectedApex := by
  constructor
  . intro h
    unfold pinned at h
    have a := h.1
    have b := h.2.1
    have c := h.2.2
    norm_num [edgeSq, v, w, z, Matrix.cons_val_two] at a b c
    have i : p 1 = p 0 := by linarith
    have j : p 2 = p 0 := by linarith
    rw [i,j] at a
    have k : (p 0 - 1)*(p 0 + 1/3) = 0 := by linarith
    cases mul_eq_zero.mp k with
    | inl h1 =>
      left
      ext t
      fin_cases t <;> norm_num [apex,Matrix.cons_val_two] <;> linarith!
    | inr h2 =>
      right
      ext t
      fin_cases t <;> norm_num [reflectedApex,diag] <;> linarith!
  intro h
  rcases h with rfl | rfl
  . exact And.intro reference_regular.2.2.1
      (And.intro reference_regular.2.2.2.2.1 reference_regular.2.2.2.2.2)
  exact reflected_regular

/-- A fourth squared distance distinguishes the endpoints exactly when
the extra anchor lies off the base plane. -/
theorem distance_gap (p : Point) :
    edgeSq p apex - edgeSq p reflectedApex = (4/3)*(1-(p 0+p 1+p 2)) := by
  norm_num [edgeSq,apex,reflectedApex,diag,Matrix.cons_val_two]
  ring

theorem fourth_anchor (p : Point) :
    edgeSq p apex = edgeSq p reflectedApex <-> p 0 + p 1 + p 2 = 1 := by
  have h := distance_gap p
  constructor <;> intro a <;> linarith

/-- The exact pointwise test with repeated measurements, unequal absolute
error bars, a common erasure mask and t arbitrary faults per explanation. -/
theorem detect {I : Type} [DecidableEq I] (s : Finset I) (a : I -> Point)
    (err : I -> Real) (he : forall i, 0 <= err i) (e t : Nat) :
    Not (ambiguous s (fun i => edgeSq (a i) apex)
      (fun i => edgeSq (a i) reflectedApex) err e t) <->
    e + 2*t < count s err (fun i => 1-((a i) 0+(a i) 1+(a i) 2)) (4/3) :=
  resolution _ _ _ _ _ _ he e t (fun i => distance_gap (a i))

/-- With the six lengths fixed and positive initial orientation, a
continuous motion of all four points cannot end at negative orientation. -/
theorem no_rigid_turn (a b c d : Real -> Point)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (fixed : forall t, Membership.mem (Set.Icc (0:Real) 1) t ->
      edgeSq (a t) (b t) = edgeSq (a 0) (b 0) /\
      edgeSq (a t) (c t) = edgeSq (a 0) (c 0) /\
      edgeSq (a t) (d t) = edgeSq (a 0) (d 0) /\
      edgeSq (c t) (d t) = edgeSq (c 0) (d 0) /\
      edgeSq (d t) (b t) = edgeSq (d 0) (b 0) /\
      edgeSq (b t) (c t) = edgeSq (b 0) (c 0))
    (start : 0 < orient (a 0) (b 0) (c 0) (d 0)) :
    Not (orient (a 1) (b 1) (c 1) (d 1) < 0) := by
  let f := fun t => orient (a t) (b t) (c t) (d t)
  have cont : Continuous f := by unfold f orient triple; fun_prop
  intro last
  have zero : Membership.mem (Set.Icc (f 1) (f 0)) (0:Real) := And.intro last.le start.le
  obtain hs := intermediate_value_Icc' (zero_le_one : (0:Real) <= 1) cont.continuousOn zero
  apply Exists.elim hs
  intro t ht
  have h := fixed t ht.1
  have eq := six_edges (a t) (b t) (c t) (d t)
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,
    six_edges,tv,tv,show orient (a t) (b t) (c t) (d t) = 0 from ht.2,
    abs_zero,abs_of_pos start] at eq
  nlinarith

/-- Barycentric coordinates of a crossing through the closed base triangle. -/
def onFace (p : Point) :=
  0 <= p 0 /\ 0 <= p 1 /\ 0 <= p 2 /\ p 0 + p 1 + p 2 = 1

/-- At least one of the three normalized squared lengths must have
dropped from one to at most a third. Crossing the plane outside the
triangle is not covered by this statement. -/
theorem face_bound (p : Point) (h : onFace p) :
    edgeSq v p <= 1/3 \/ edgeSq w p <= 1/3 \/ edgeSq z p <= 1/3 := by
  let s := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
  have sum := h.2.2.2
  have m : s <= max (p 0) (max (p 1) (p 2)) := by
    let u := max (p 0) (max (p 1) (p 2))
    have i : p 0 <= u := le_max_left ..
    have j : p 1 <= u := (le_max_left _ _).trans (le_max_right _ _)
    have k : p 2 <= u := (le_max_right _ _).trans (le_max_right _ _)
    change s <= u
    unfold s
    linarith only [mul_le_mul_of_nonneg_left i h.1,
      mul_le_mul_of_nonneg_left j h.2.1,mul_le_mul_of_nonneg_left k h.2.2.1,
      congrArg (fun x => x*u) sum]
  have lo : 1/3 <= s := by
    unfold s
    nlinarith [sq_nonneg (p 0-p 1),sq_nonneg (p 1-p 2),sq_nonneg (p 2-p 0)]
  unfold s at m lo
  rw [le_max_iff,le_max_iff] at m
  norm_num [edgeSq,v,w,z,Matrix.cons_val_two]
  rcases m with i | j | k
  . left; linarith
  . right; left; linarith
  right; right; linarith

def turn (t : Real) := diag (1 - 4*t/3)

/-- The centroid route realizes the optimal minimum squared length. -/
theorem sharp_turn :
    Continuous turn /\ turn 0 = apex /\ turn 1 = reflectedApex /\
    onFace (turn (1/2)) /\
    forall t, Membership.mem (Set.Icc (0:Real) 1) t ->
      forall a, a = v \/ a = w \/ a = z ->
        1/3 <= edgeSq a (turn t) /\ edgeSq a (turn t) <= 1 := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . unfold turn diag; fun_prop
  . ext i; fin_cases i <;> norm_num [turn,diag,apex,Matrix.cons_val_two]
  . norm_num [turn,reflectedApex]
  . norm_num [onFace,turn,diag]
  intro t ht a ha
  have e : edgeSq a (turn t) = 1/3 + (2/3)*(1-2*t)^2 := by
    rcases ha with rfl | rfl | rfl <;>
      norm_num [edgeSq,v,w,z,turn,diag,Matrix.cons_val_two] <;> ring
  rw [e]
  constructor
  . exact le_add_of_nonneg_right (by positivity)
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

/-- With the base clamped, permit incident squared lengths between b and
one. The crossing must be through the closed face, not just its plane. -/
theorem inversion_iff (b : Real) :
    (Exists fun f : Real -> Point => Continuous f /\ f 0 = apex /\ f 1 = reflectedApex /\
      (Exists fun t => Membership.mem (Set.Icc (0:Real) 1) t /\ onFace (f t)) /\
      forall t, Membership.mem (Set.Icc (0:Real) 1) t ->
        forall a, a = v \/ a = w \/ a = z ->
          b <= edgeSq a (f t) /\ edgeSq a (f t) <= 1) <-> b <= 1/3 := by
  constructor
  . intro h
    apply Exists.elim h
    intro f hf
    apply Exists.elim hf.2.2.2.1
    intro t k
    have bounds := hf.2.2.2.2 t k.1
    rcases face_bound _ k.2 with x | y | r
    . exact (bounds v (by simp)).1.trans x
    . exact (bounds w (by simp)).1.trans y
    exact (bounds z (by simp)).1.trans r
  intro lower
  have h := sharp_turn
  refine Exists.intro turn (And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
    (And.intro (Exists.intro (1/2) (And.intro (by norm_num) h.2.2.2.1)) ?_))))
  intro t ht a ha
  have k := h.2.2.2.2 t ht a ha
  exact And.intro (lower.trans k.1) k.2

/-- The base v, w, -v, -w is a square. An apex with all four bars
of unit length can occupy either pole. This corner has degree four. -/
theorem square_pyramid (p : Point) :
    (edgeSq v p = 1 /\ edgeSq w p = 1 /\ edgeSq (-v) p = 1 /\ edgeSq (-w) p = 1) <->
      p = z \/ p = -z := by
  constructor
  . intro h
    have h1 := h.1
    have h2 := h.2
    norm_num [v,w,edgeSq,Matrix.cons_val_two] at h1 h2
    have a : p 0 = 0 := by linarith [h2.2.1]
    have b : p 1 = 0 := by linarith [h2.1,h2.2.2]
    rw [a,b] at h1
    have val : (p 2-1)*(p 2+1) = 0 := by linarith
    cases mul_eq_zero.mp val with
    | inl hp =>
      left
      ext t
      fin_cases t <;> norm_num [z,Matrix.cons_val_two] <;> linarith!
    | inr hp =>
      right
      ext t
      fin_cases t <;> norm_num [z,Matrix.cons_val_two] <;> linarith!
  intro h
  rcases h with rfl | rfl <;> norm_num [v,w,z,edgeSq,Matrix.cons_val_two]

/-- Like the pinned tetrahedral corner, this pinned four-bar corner has
no continuous route between its two exact positions. -/
theorem square_locked (f : Real -> Point) (cont : Continuous f)
    (start : f 0 = z) (finish : f 1 = -z)
    (bars : forall t, Membership.mem (Set.Icc (0:Real) 1) t ->
      edgeSq v (f t) = 1 /\ edgeSq w (f t) = 1 /\
      edgeSq (-v) (f t) = 1 /\ edgeSq (-w) (f t) = 1) : False := by
  have hc : Continuous (fun t => f t 2) := by fun_prop
  have mid := intermediate_value_Icc' (zero_le_one : (0:Real) <= 1) hc.continuousOn
    (show Membership.mem (Set.Icc (f 1 2) (f 0 2)) 0 by
      norm_num [start,finish,z,Matrix.cons_val_two])
  apply Exists.elim mid
  intro t ht
  have eq : f t 2 = 0 := ht.2
  rcases (square_pyramid (f t)).mp (bars t ht.1) with h | h <;>
    norm_num [h,z,Matrix.cons_val_two] at eq

/-- If lengths can change, a square pyramid also permits a single apex
to cross its base. A half-unit lower bound already suffices here. -/
theorem square_turn :
    let f := fun t : Real => HSMul.hSMul (1-2*t) z
    Continuous f /\ f 0 = z /\ f 1 = -z /\ f (1/2) = 0 /\
    forall t, Membership.mem (Set.Icc (0:Real) 1) t ->
      forall a, a = v \/ a = w \/ a = -v \/ a = -w ->
        1/2 <= edgeSq a (f t) /\ edgeSq a (f t) <= 1 := by
  intro f
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . unfold f; fun_prop
  . simp [f]
  . norm_num [f]
  . norm_num [f]
  intro t ht a ha
  have eq : edgeSq a (f t) = 1/2 + (1/2)*(1-2*t)^2 := by
    rcases ha with rfl | rfl | rfl | rfl <;>
      norm_num [f,edgeSq,v,w,z,Matrix.cons_val_two] <;> ring
  rw [eq]
  constructor
  . exact le_add_of_nonneg_right (by positivity)
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

/-- For syn1_03-C18 take the exterior angle to mean the supplement.
Reverse just one of the two perpendicular-to-edge rays. -/
def cosine (a b : Point) : Real := dotProduct a b / Real.sqrt (q a * q b)

theorem angle_readings :
    let a := tangent (w-v) (z-v)
    let b := tangent (w-v) (apex-v)
    spread a b = 8/9 /\ spread a (-b) = 8/9 /\
    cosine a b = 1/3 /\ cosine a (-b) = -1/3 := by
  intro a b
  have d : q a * q b = 36 := by
    norm_num [a,b,tangent,q,dotProduct,Fin.sum_univ_three,v,w,z,apex,Matrix.cons_val_two]
  have root : Real.sqrt 36 = 6 := by
    rw [show (36:Real) = 6^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have prod : dotProduct a b = 2 := by
    norm_num [a,b,tangent,q,dotProduct,Fin.sum_univ_three,v,w,z,apex,Matrix.cons_val_two]
  have neg : q (-b) = q b := by simp [q]
  norm_num [cosine,spread,gram,neg,d,root,prod]

end Fuller.Revisit
