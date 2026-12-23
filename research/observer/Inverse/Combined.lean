import Inverse.Loop
import Inverse.Timing
import Inverse.Compact

/-! What complete triangular bills determine, before choosing coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Loop
open Observer.Timing Observer.MetricRecovery Observer.PlanarCost MeasureTheory

variable {V : Type} {T U : V -> V -> Real}

def SameLoops (T U : V -> V -> Real) : Prop :=
  forall x y z, Ne x y -> Ne y z -> Ne z x ->
    triangle T x y z = triangle U x y z

private theorem extend (p : Fin 5 -> V) (inj : Function.Injective p)
    {a b : V} (ab : Ne a b) :
    exists q : Fin 5 -> V, Function.Injective q /\ q 0 = a /\ q 1 = b := by
  classical
  let f := fun i => Equiv.swap (p 0) a (p i)
  have fi : Function.Injective f := (Equiv.swap (p 0) a).injective.comp inj
  have f0 : f 0 = a := Equiv.swap_apply_left _ _
  have ne : Ne a (f 1) := by rw [<- f0]; exact fi.ne (by decide)
  refine Exists.intro (fun i => Equiv.swap (f 1) b (f i))
    (And.intro ((Equiv.swap (f 1) b).injective.comp fi) (And.intro ?_ ?_))
  . change Equiv.swap (f 1) b (f 0) = a
    rw [f0]
    exact Equiv.swap_apply_of_ne_of_ne ne ab
  . exact Equiv.swap_apply_left _ _

theorem radar_eq (p : Fin 5 -> V) (inj : Function.Injective p)
    (data : SameLoops T U) {a b : V} (ab : Ne a b) :
    radar T a b = radar U a b := by
  apply (extend p inj ab).elim
  intro q h
  have eq : SameLoops (radar T) (radar U) := by
    intro x y z xy yz zx
    have l := data x y z xy yz zx
    have r := data x z y zx.symm yz.symm xy.symm
    unfold triangle at *
    unfold radar
    linarith only [l,r]
  have sym (D : V -> V -> Real) (x y : V) : radar D x y = radar D y x := by
    unfold radar
    rw [add_comm]
  have e := pair_eq (sym T) (sym U) eq q h.1
  rwa [h.2.1, h.2.2] at e

/-- For tables with matching diagonals on five or more sites, all oriented
triangles characterize the entire table up to differences of site potentials. -/
theorem loops_iff_gauge (p : Fin 5 -> V) (inj : Function.Injective p)
    (diag : forall x, T x x = U x x) :
    SameLoops T U <-> Gauge T U := by
  constructor
  . intro data
    refine (gauge_iff (p 0)).mpr (And.intro ?_ (data (p 0)))
    intro x y
    by_cases h : x = y
    . rw [h,diag]
    have eq := radar_eq p inj data h
    unfold radar at eq
    linarith only [eq]
  . exact fun gauge x y z _ _ _ => triangle_eq gauge x y z

/-- Signals are allowed to wait. Arrival is a threshold in the two
local clocks. This is a model of observed sites, not a continuum. -/
def reaches (D : V -> V -> Real) (x y : V) (start finish : Real) : Prop :=
  start + D x y <= finish

theorem loops_iff_reach (p : Fin 5 -> V) (inj : Function.Injective p)
    (diag : forall x, T x x = U x x) :
    SameLoops T U <-> exists b : V -> Real, forall x y s t,
      (reaches T x y s t <-> reaches U x y (s + b x) (t + b y)) := by
  rw [loops_iff_gauge p inj diag]
  constructor
  . intro h
    apply h.elim
    intro b shift
    refine Exists.intro b ?_
    intro x y s t
    unfold reaches
    rw [shift]
    constructor <;> intro h1 <;> linarith only [h1]
  . intro h
    apply h.elim
    intro b hit
    refine Exists.intro b ?_
    intro x y
    have l := (hit x y 0 (T x y)).mp (by unfold reaches; simp)
    have r := (hit x y 0 (b x + U x y - b y)).mpr (by unfold reaches; linarith)
    unfold reaches at l r
    linarith only [l,r]

/-- MetricRecovery supplies the physical interpretation, conditional
on constant propagation speed, reciprocity and constant clock offsets. -/
theorem calibrated_geometry {C F : V -> V -> Real}
    {D E : PseudoMetricSpace V} {s price fee : Real} {u v : V -> Real}
    (p : Fin 5 -> V) (inj : Function.Injective p) (data : SameLoops T U)
    (fit : MetricRecovery.Fits T C D s price u) (fit' : MetricRecovery.Fits U F E s fee v)
    (a b : V) : D.dist a b = E.dist a b := by
  by_cases h : a = b
  . rw [h,D.dist_self,E.dist_self]
  rw [(recover fit a b).1, (recover fit' a b).1, radar_eq p inj data h]


private theorem variation (x y z : Real) :
    2 * (max x (max y z) - min x (min y z)) =
      |x-y| + |y-z| + |z-x| := by
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

/-- The three-reader perimeter itself is exactly a loop bill. This
also works on a line, where the segment is counted twice. -/
theorem triangle_hull (x y z : Complex) :
    boundaryLength {x,y,z} = triangle dist x y z := by
  have ne : ({x,y,z} : Finset Complex).Nonempty := Finset.insert_nonempty _ _
  have p := polygon_cauchy id {x,y,z} ne
  rw [Finset.image_id] at p
  rw [p]
  let f (a b : Complex) (t : Real) := |coord a t - coord b t|
  have hf (a b) : IntervalIntegrable (f a b) volume 0 Real.pi :=
    ((continuous_coord a).sub (continuous_coord b)).abs.intervalIntegrable _ _
  have eq : (fun t => 2 * width id {x,y,z} ne t) =
      fun t => f x y t + f y z t + f z x t := by
    funext t
    unfold width
    rw [Finset.sup'_insert (Finset.insert_nonempty y {z}),
      Finset.inf'_insert (Finset.insert_nonempty y {z}),
      Finset.sup'_insert (Finset.singleton_nonempty z),
      Finset.inf'_insert (Finset.singleton_nonempty z),
      Finset.sup'_singleton, Finset.inf'_singleton]
    exact variation (coord x t) (coord y t) (coord z t)
  have ar := congrArg (fun g => intervalIntegral g 0 Real.pi volume) eq
  dsimp only at ar
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hf x y).add (hf y z)) (hf z x),
    intervalIntegral.integral_add (hf x y) (hf y z)] at ar
  unfold f at ar
  simp_rw [edge_integral] at ar
  unfold perimeter triangle
  linarith only [ar]

/-- The complete labelled three-point perimeter data determine all
pair distances, without a chosen origin, axes or cyclic ordering. -/
theorem planar_inverse (p : Fin 5 -> V) (inj : Function.Injective p)
    (z w : V -> Complex)
    (data : forall a b c, Ne a b -> Ne b c -> Ne c a ->
      boundaryLength {z a,z b,z c} = boundaryLength {w a,w b,w c})
    (x y : V) : dist (z x) (z y) = dist (w x) (w y) := by
  by_cases xy : x = y
  . rw [xy, dist_self, dist_self]
  apply (extend p inj xy).elim
  intro q h
  let D (a b : V) := dist (z a) (z b)
  let E (a b : V) := dist (w a) (w b)
  have eq : SameLoops D E := by
    intro a b c ab bc ca
    have k := data a b c ab bc ca
    rw [triangle_hull,triangle_hull] at k
    exact k
  have k := pair_eq (D := D) (E := E) (fun _ _ => dist_comm _ _)
    (fun _ _ => dist_comm _ _) eq q h.1
  rw [h.2.1,h.2.2] at k
  exact k


end Observer.Loop
