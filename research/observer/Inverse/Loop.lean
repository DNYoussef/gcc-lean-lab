import CausalCost

/-! A three-hop loop bill is an observation. It is not a claim that a
broadcast schedule attains any lower bound. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Loop
open CausalCost

variable {V : Type}

def triangle (D : V -> V -> Real) (a b c : V) : Real :=
  D a b + D b c + D c a

/-- The returning bit closes the loop. Each relay only echoes what it heard. -/
def tour (a b c : V) : Plan V 1 3 where
  src := a
  tx := ![a,b,c]
  rx := ![b,c,a]
  bit := fun p _ => p 0

theorem tour_spec (a b c : V) (D : V -> V -> Real) :
    Local (tour a b c) /\ Reads (tour a b c) b /\ Reads (tour a b c) c /\
    cost (tour a b c) D = triangle D a b c := by
  refine And.intro ?_ (And.intro (Or.inr ?_) (And.intro (Or.inr ?_) ?_))
  . intro i x y h e
    fin_cases i
    . exact absurd rfl h
    . exact e 0 (by decide) rfl
    . exact e 1 (by decide) rfl
  . intro x y e
    funext i
    fin_cases i
    exact e 0 rfl
  . intro x y e
    funext i
    fin_cases i
    exact e 1 rfl
  . simp [tour, cost, triangle, Fin.sum_univ_succ, add_assoc]

def estimate (T : V -> V -> V -> Real) (p : Fin 5 -> V) : Real :=
  (2 * (T (p 0) (p 1) (p 2) + T (p 0) (p 1) (p 3) +
        T (p 0) (p 1) (p 4) + T (p 2) (p 3) (p 4)) -
    (T (p 0) (p 2) (p 3) + T (p 0) (p 2) (p 4) + T (p 0) (p 3) (p 4) +
     T (p 1) (p 2) (p 3) + T (p 1) (p 2) (p 4) + T (p 1) (p 3) (p 4))) / 6

theorem exact_pair (D : V -> V -> Real) (sym : forall x y, D x y = D y x)
    (p : Fin 5 -> V) : estimate (triangle D) p = D (p 0) (p 1) := by
  unfold estimate triangle
  rw [sym (p 2) (p 0), sym (p 3) (p 0), sym (p 4) (p 0),
      sym (p 3) (p 1), sym (p 4) (p 1), sym (p 4) (p 2)]
  ring

def Fits (T : V -> V -> V -> Real) (D : V -> V -> Real) (e : Real) : Prop :=
  forall x y z, Ne x y -> Ne y z -> Ne z x -> |T x y z - triangle D x y z| <= e

/-- Uniform additive errors may be perfectly correlated. -/
theorem error_bound {T : V -> V -> V -> Real} {D : V -> V -> Real} {e : Real}
    (sym : forall x y, D x y = D y x) (ok : Fits T D e)
    (p : Fin 5 -> V) (inj : Function.Injective p) :
    |estimate T p - D (p 0) (p 1)| <= 7 * e / 3 := by
  have h (i j k : Fin 5) (a : Ne i j) (b : Ne j k) (c : Ne k i) :=
    abs_le.mp (ok _ _ _ (inj.ne a) (inj.ne b) (inj.ne c))
  rw [<- exact_pair D sym p]
  unfold estimate
  have t012 := h 0 1 2 (by decide) (by decide) (by decide)
  have t013 := h 0 1 3 (by decide) (by decide) (by decide)
  have t014 := h 0 1 4 (by decide) (by decide) (by decide)
  have t234 := h 2 3 4 (by decide) (by decide) (by decide)
  have t023 := h 0 2 3 (by decide) (by decide) (by decide)
  have t024 := h 0 2 4 (by decide) (by decide) (by decide)
  have t034 := h 0 3 4 (by decide) (by decide) (by decide)
  have t123 := h 1 2 3 (by decide) (by decide) (by decide)
  have t124 := h 1 2 4 (by decide) (by decide) (by decide)
  have t134 := h 1 3 4 (by decide) (by decide) (by decide)
  apply abs_le.mpr
  constructor <;> linarith

/-- With exact readings, ten bills determine a pair.
There is no statistical independence premise. -/
theorem pair_eq {D E : V -> V -> Real}
    (sym : forall x y, D x y = D y x) (sym' : forall x y, E x y = E y x)
    (data : forall x y z, Ne x y -> Ne y z -> Ne z x -> triangle D x y z = triangle E x y z)
    (p : Fin 5 -> V) (inj : Function.Injective p) : D (p 0) (p 1) = E (p 0) (p 1) := by
  have ok : Fits (triangle D) E 0 := by
    intro x y z xy yz zx
    rw [data x y z xy yz zx, sub_self, abs_zero]
  have h := error_bound sym' ok p inj
  rw [exact_pair D sym] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [h]))

/-- The metric axioms for a real-valued price table. -/
structure MetricTable (D : V -> V -> Real) : Prop where
  zero : forall x, D x x = 0
  pos : forall x y, Ne x y -> 0 < D x y
  sym : forall x y, D x y = D y x
  tri : forall x y z, D x z <= D x y + D y z

open scoped Classical in
private def variant (f : V -> Prop) (r : Real) (x y : V) : Real :=
  if x = y then 0 else 30 + r * (if f x then (if f y then 7 else -2)
    else (if f y then -2 else 1))

private theorem valid (f : V -> Prop) {r : Real} (hr : r = 1 \/ r = -1) :
    MetricTable (variant f r) := by
  classical
  have bound (x y : V) (ne : Ne x y) :
      23 <= variant f r x y /\ variant f r x y <= 37 := by
    unfold variant
    rw [if_neg ne]
    rcases hr with h|h <;> rw [h] <;> split_ifs <;> norm_num
  have zero (x) : variant f r x x = 0 := by simp [variant]
  have nn (x y) : 0 <= variant f r x y := by
    by_cases h : x = y
    . rw [h, zero]
    linarith only [(bound x y h).1]
  constructor
  . exact zero
  . exact fun x y h => by linarith only [(bound x y h).1]
  . intro x y
    by_cases h : x = y
    . rw [h]
    unfold variant
    rw [if_neg h, if_neg (Ne.symm h)]
    split_ifs <;> rfl
  . intro x y z
    by_cases a : x = y
    . rw [a, zero, zero_add]
    by_cases b : y = z
    . rw [b, zero, add_zero]
    by_cases c : x = z
    . rw [c, zero]
      exact add_nonneg (nn _ _) (nn _ _)
    linarith only [(bound x z c).2, (bound x y a).1, (bound y z b).1]

/-- Every distinct triple costs within three of 90 for both metrics,
but a chosen distance is 23 or 37. Even all triangles on more sites
cannot improve the uniform factor 7/3 over general metric tables. -/
theorem sharp (a b : V) (ab : Ne a b) :
    exists D E : V -> V -> Real, MetricTable D /\ MetricTable E /\
      Fits (fun _ _ _ => 90) D 3 /\ Fits (fun _ _ _ => 90) E 3 /\
      D a b = 23 /\ E a b = 37 := by
  classical
  let f (x : V) := x = a \/ x = b
  have fits (r : Real) (hr : r = 1 \/ r = -1) :
      Fits (fun _ _ _ => 90) (variant f r) 3 := by
    intro x y z xy yz zx
    have no : f x -> f y -> f z -> False := by
      unfold f
      grind
    unfold triangle variant
    rw [if_neg xy,if_neg yz,if_neg zx]
    rcases hr with h|h <;> rw [h] <;> split_ifs <;> norm_num <;> exact no (by assumption) (by assumption) (by assumption)
  refine Exists.intro (variant f (-1)) (Exists.intro (variant f 1)
    (And.intro (valid f (Or.inr rfl)) (And.intro (valid f (Or.inl rfl))
      (And.intro (fits _ (Or.inr rfl)) (And.intro (fits _ (Or.inl rfl)) ?_)))))
  norm_num [variant, f, ab]

private def rect (w h : Real) : Fin 4 -> Complex :=
  ![Complex.mk 0 0, Complex.mk w 0, Complex.mk w h, Complex.mk 0 h]

private def table (w h d : Real) : Fin 4 -> Fin 4 -> Real :=
  ![![0,w,d,h],![w,0,h,d],![d,h,0,w],![h,d,w,0]]

private theorem rect_dist {w h d : Real} (hw : 0 < w) (hh : 0 < h) (hd : 0 < d)
    (py : w^2 + h^2 = d^2) (x y : Fin 4) :
    dist (rect w h x) (rect w h y) = table w h d x y := by
  have nn : 0 <= table w h d x y := by
    fin_cases x <;> fin_cases y <;> simp [table] <;> positivity
  have sq : dist (rect w h x) (rect w h y) ^ 2 = table w h d x y ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    fin_cases x <;> fin_cases y <;> simp [rect,table] <;> nlinarith only [py]
  have nonneg : 0 <= dist (rect w h x) (rect w h y) := dist_nonneg
  nlinarith only [sq,nn,nonneg]

private theorem total (w h d : Real) (x y z : Fin 4) (xy : Ne x y)
    (yz : Ne y z) (zx : Ne z x) :
    triangle (table w h d) x y z = w + h + d := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first | exact (xy rfl).elim | exact (yz rfl).elim | exact (zx rfl).elim |
      simp [triangle,table] <;> ring

theorem four_fail :
    exists p q : Fin 4 -> Complex,
      (forall x y z, Ne x y -> Ne y z -> Ne z x ->
        triangle (fun i j => dist (p i) (p j)) x y z = 60 /\
        triangle (fun i j => dist (q i) (q j)) x y z = 60) /\
      dist (p 0) (p 1) = 15 /\ dist (q 0) (q 1) = 10 := by
  have a := rect_dist (w := 15) (h := 20) (d := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := rect_dist (w := 10) (h := 24) (d := 26)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine Exists.intro (rect 15 20) (Exists.intro (rect 10 24) (And.intro ?_ ?_))
  . intro x y z xy yz zx
    simp_rw [a,b]
    rw [total _ _ _ x y z xy yz zx, total _ _ _ x y z xy yz zx]
    norm_num
  . rw [a,b]
    simp [table]


end Observer.Loop
