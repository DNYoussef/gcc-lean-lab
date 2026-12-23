import UnifiedProbe

/-! Access to raw algebraic contractions. The frame, the source and its
coupling are known. A probe setting is an input, not a construction of
an instrument. Bias may vary across probes within a known diameter. -/
set_option autoImplicit false
noncomputable section
namespace Observer.GravityAccess
open Observer.Gravity Observer.DualReading

variable {P I : Type}

/-- The offset may be arbitrarily large, but two probes may disagree
in offset by at most d. Each reading also has a bounded error e. -/
def Report (x y : I -> Real) (e d : Real) :=
  Exists fun b : I -> Real => (forall i j, abs (b i - b j) <= d) /\
    forall i, abs (y i - x i - b i) <= e

/-- This mismatch budget costs exactly half its size in effective
per-channel error. In particular d = 0 recovers the common-offset model. -/
theorem report_iff (x y : I -> Real) (e d : Real) (he : 0 <= e) (hd : 0 <= d) :
    Report x y e d <-> Fits x y (fun _ => e + d/2) := by
  constructor
  . intro rep
    cases rep; rename_i b h
    let s := Set.range b
    have upper (i : I) : Membership.mem (upperBounds s) (b i + d) := by
      intro a ha
      cases ha; rename_i j hj
      subst a
      linarith only [(abs_le.mp (h.1 j i)).2]
    refine Exists.intro (sSup s - d/2) ?_
    intro i
    have mem : Membership.mem s (b i) := Set.mem_range_self i
    have lo := le_csSup (s := s) (Exists.intro _ (upper i)) mem
    have hi := csSup_le (s := s) (Exists.intro _ mem) (upper i)
    apply abs_le.mpr
    constructor <;> linarith only [lo, hi, abs_le.mp (h.2 i)]
  intro fit
  cases fit; rename_i a h
  let b (i : I) := max (a - d/2) (min (a + d/2) (y i - x i))
  have range (i : I) : a - d/2 <= b i /\ b i <= a + d/2 :=
    And.intro (le_max_left _ _) (max_le (by linarith) (min_le_left _ _))
  refine Exists.intro b (And.intro ?_ ?_)
  . intro i j
    apply abs_le.mpr
    constructor <;> linarith only [range i, range j]
  intro i
  have bound := abs_le.mp (h i)
  unfold b
  apply abs_le.mpr
  constructor
  . have h1 : max (a - d/2) (min (a + d/2) (y i - x i)) <= y i - x i + e :=
      max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))
    linarith only [h1]
  . have h2 : y i - x i - e <= max (a - d/2) (min (a + d/2) (y i - x i)) :=
      le_max_of_le_right (le_min (by linarith) (by linarith))
    linarith only [h2]

variable (T : P -> SymForm) (k L width : Real) (a : I -> Setting P)

/-- All algebraic solutions in the specified interval of constants. -/
abbrev World := {w : Observer.Recovery.Model P //
  Solves w.1 T k w.2 /\ L <= w.2 /\ w.2 <= L + width}

def Accurate (e d r : Real) :=
  Exists fun read : (I -> Real) -> Real =>
    forall (w : World T k L width) y,
      Report (fun i => readAt w.val.1 (a i)) y e d -> abs (w.val.2 - read y) <= r

theorem common (e r : Real) (he : 0 <= e) :
    Accurate T k L width a e 0 r <->
      Within (fun (w : World T k L width) i => readAt w.val.1 (a i))
        (fun w => w.val.2) (fun _ => e) r := by
  simp only [Accurate, Within, report_iff _ _ _ _ he (le_refl 0), zero_div, add_zero]

/-- A sharp bound in raw units of the constant. Any number of probes,
including infinitely many, is covered when the largest separation in
metric weights is attained. No pair of equal weights gives a gain. -/
theorem diameter (e d r : Real) (he : 0 <= e) (hd : 0 <= d) (hr : 0 <= r)
    (i j : I) (D : Real) (attain : weight (a i) - weight (a j) = D)
    (cap : forall s t, weight (a s) - weight (a t) <= D) :
    Accurate T k L width a e d r <->
      width <= 2*r \/ (0 < D /\ 2*e+d <= r*D) := by
  let x (w : World T k L width) (s : I) := readAt w.val.1 (a s)
  let target (w : World T k L width) := w.val.2
  let g (s : I) := weight (a s)
  have resp (u v : World T k L width) (s : I) :
      x u s - x v s = (target u - target v) * g s := by
    unfold x target g
    rw [reading u.property.1, reading v.property.1]
    ring
  unfold Accurate
  simp only [report_iff _ _ _ _ he hd]
  change Within x target (fun _ => e + d/2) r <-> _
  rw [Observer.DualReading.affine _ _ _ g _ resp]
  constructor
  . intro ok
    by_contra bad
    have wide : 2*r < width := lt_of_not_ge (fun h => bad (Or.inl h))
    have gap : Exists fun z : Real =>
        2*r < z /\ z <= width /\ z*D <= 4*e + 2*d := by
      by_cases pos : 0 < D
      . have h : r*D < 2*e+d := lt_of_not_ge
          (fun le => bad (Or.inr (And.intro pos le)))
        refine Exists.intro (min width ((4*e+2*d)/D))
          (And.intro (lt_min wide (by apply lt_of_mul_lt_mul_right _ pos.le; field_simp; linarith only [h]))
            (And.intro (min_le_left _ _) ?_))
        apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) pos.le)
        field_simp
        exact le_rfl
      exact Exists.intro width (And.intro wide (And.intro le_rfl
        (le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_gt pos))
          (by positivity))))
    cases gap; rename_i z hz
    have nz : 0 <= z := by linarith only [hr, hz.1]
    cases realize T k (L+z); rename_i R sol
    cases realize T k L; rename_i S base
    let u : World T k L width := Subtype.mk (R,L+z)
      (And.intro sol (And.intro (by dsimp; linarith) (by dsimp; linarith [hz.2.1])))
    let v : World T k L width := Subtype.mk (S,L)
      (And.intro base (And.intro le_rfl (by dsimp; linarith)))
    have eq : target u - target v = z := by dsimp [target, u, v]; ring
    apply hz.1.not_ge
    rw [<- eq]
    apply ok
    intro s t
    rw [eq]
    exact le_trans (mul_le_mul_of_nonneg_left (cap s t) nz) (by linarith only [hz.2.2])
  intro h u v collision
  cases h with
  | inl bound =>
    unfold target
    linarith only [u.property.2, v.property.2, bound]
  | inr pair =>
    have hh := collision i j
    unfold g at hh
    rw [attain] at hh
    apply le_of_mul_le_mul_right _ pair.1
    linarith only [hh, pair.2]

/-- No collection of normalized timelike contractions can improve on
the interval midpoint under a free common offset. -/
theorem timelike (e d r : Real) (he : 0 <= e) (hd : 0 <= d) (hr : 0 <= r)
    (i : I) (unit : forall s, weight (a s) = 1) :
    Accurate T k L width a e d r <-> width <= 2*r := by
  rw [diameter T k L width a e d r he hd hr i i 0 (sub_self _)
    (by intro s t; rw [unit, unit, sub_self])]
  simp

/-- With a unit timelike and a null setting, even adding all causal
settings of weights between zero and one cannot improve this threshold. -/
theorem causal (e d r : Real) (he : 0 <= e) (hd : 0 <= d) (hr : 0 <= r)
    (i j : I) (time : weight (a i) = 1) (light : weight (a j) = 0)
    (bound : forall s, 0 <= weight (a s) /\ weight (a s) <= 1) :
    Accurate T k L width a e d r <-> width <= 2*r \/ 2*e+d <= r := by
  rw [diameter T k L width a e d r he hd hr i j 1 (by rw [time, light, sub_zero])
    (by intro s t; linarith only [bound s, bound t])]
  simp

/-- Opposite unit signs attain the full normalized range of contrasts. -/
theorem signed (e d r : Real) (he : 0 <= e) (hd : 0 <= d) (hr : 0 <= r)
    (i j : I) (time : weight (a i) = 1) (space : weight (a j) = -1)
    (bound : forall s, abs (weight (a s)) <= 1) :
    Accurate T k L width a e d r <-> width <= 2*r \/ e+d/2 <= r := by
  rw [diameter T k L width a e d r he hd hr i j 2 (by rw [time, space]; norm_num)
    (by intro s t; linarith only [abs_le.mp (bound s), abs_le.mp (bound t)])]
  rw [and_iff_right (by norm_num : (0 : Real) < 2)]
  apply or_congr_right
  constructor <;> intro h <;> linarith only [h]

end Observer.GravityAccess
