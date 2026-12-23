import MetricRecovery

/-! Directed loop totals and the ambiguity of clock origins.
The diagonal is included in the reciprocal data. Only triangles of
distinct sites through one reference site are needed. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Timing
open Observer.MetricRecovery

variable {V : Type} {T U : V -> V -> Real}

def Gauge (T U : V -> V -> Real) : Prop :=
  exists b : V -> Real, forall x y, U x y = T x y + b y - b x

theorem triangle_eq (h : Gauge T U) (x y z : V) :
    T x y + T y z + T z x = U x y + U y z + U z x := by
  cases h
  rename_i b shift
  rw [shift, shift y z, shift z x]
  ring

/-- The difference on links out of the reference site supplies a potential. -/
theorem gauge_iff (o : V) :
    Gauge T U <->
      (forall x y, T x y + T y x = U x y + U y x) /\
      (forall x y, Ne o x -> Ne x y -> Ne y o ->
        T o x + T x y + T y o = U o x + U x y + U y o) := by
  constructor
  . intro h
    refine And.intro ?_ (fun x y _ _ _ => triangle_eq h o x y)
    cases h
    rename_i b shift
    intro x y
    rw [shift, shift y x]
    ring
  . intro h
    refine Exists.intro (fun x => U o x - T o x) ?_
    intro x y
    by_cases ox : o = x
    . subst x
      linarith only [h.1 o o]
    by_cases xy : x = y
    . subst y
      linarith only [h.1 x x]
    by_cases yo : y = o
    . subst y
      linarith only [h.1 o o, h.1 o x]
    linarith only [h.2 x y ox xy yo, h.1 o y]

/-- Subtracting the reversed triangle determines the antisymmetric
part up to a clock shift, even without any reciprocal measurements. -/
theorem offset_gauge (o : V)
    (tri : forall x y, Ne o x -> Ne x y -> Ne y o ->
      T o x + T x y + T y o = U o x + U x y + U y o) :
    Gauge (offset T) (offset U) := by
  apply (gauge_iff o).mpr
  unfold offset
  constructor
  . intro x y
    ring
  . intro x y ox xy yo
    linarith only [tri x y ox xy yo, tri y x yo.symm xy.symm ox.symm]

/-- On three sites, symmetric two-unit links with shifted clocks
produce exactly the readings of asymmetric links with aligned clocks. -/
theorem one_way_ambiguity :
    exists T U : Fin 3 -> Fin 3 -> Real,
      (forall x, T x x = 0 /\ U x x = 0) /\
      (forall x y, Ne x y -> 0 < T x y /\ 0 < U x y) /\
      Gauge T U /\ T 0 1 = 2 /\ T 1 0 = 2 /\ U 0 1 = 3 /\ U 1 0 = 1 := by
  let T (x y : Fin 3) : Real := if x = y then 0 else 2
  let b (x : Fin 3) : Real := if x = 0 then 0 else 1
  let U (x y : Fin 3) := T x y + b y - b x
  refine Exists.intro T (Exists.intro U (And.intro ?_ (And.intro ?_
    (And.intro (Exists.intro b (fun _ _ => rfl)) ?_))))
  . intro x
    simp [U, T]
  . intro x y xy
    simp only [U, T, if_neg xy, b]
    split_ifs <;> norm_num
  . norm_num [U, T, b]


end Observer.Timing
