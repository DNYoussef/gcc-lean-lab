import VacancyReading

namespace VacancyReading
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def relabel (f : Int -> Int) (p : V) : V := (f p.1, f p.2.1, f p.2.2)

/-- Odd coordinate changes commute with all 48 actions on a pair. -/
theorem commute (f : Int -> Int) (odd : forall a, f (-a) = -f a)
    (p : Pair) :
    (images p).map (both (relabel f)) = images (both (relabel f) p) := by
  simp only [images, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, both, relabel, Int.one_mul,
    Int.neg_mul, odd]

theorem preserve (f : Int -> Int) (odd : forall a, f (-a) = -f a)
    {x y z : V} (h : samePair x y z = true) :
    samePair (relabel f x) (relabel f y) (relabel f z) = true := by
  simp only [samePair, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at *
  cases h; rename_i p hp'

  have hp := hp'.1
  have he := hp'.2
  refine Exists.intro (both (relabel f) p) (And.intro ?_ ?_)
  next =>
    change List.Mem _ (images (both (relabel f) (x,y)))
    rw [<- commute f odd]
    exact List.mem_map.mpr (Exists.intro p (And.intro hp rfl))
  next =>
    rcases he with e | e
    next => exact Or.inl (congrArg (both (relabel f)) e)
    next => exact Or.inr (congrArg (both (relabel f)) e)

theorem onBase {y z : V} (hy : List.Mem y (partners base)) (hz : List.Mem z (partners base)) :
    Iff (readout base y = readout base z) (samePair base y z = true) := by
  have c := List.all_eq_true.mp classification y hy
  simp only [Bool.and_eq_true] at c
  have inv := c.1
  have sep := c.2
  constructor
  next =>
    intro e
    simpa [e] using List.all_eq_true.mp sep z hz
  next =>
    intro h
    simp only [samePair, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    cases h; rename_i p hp'

    have hp := hp'.1
    have he := hp'.2
    have hi := List.all_eq_true.mp inv p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    rcases he with e | e
    next => rw [e] at hi; exact hi.1.symm
    next => rw [e] at hi; exact hi.2.symm

/-- Normalize three distinct nonzero magnitudes to 1,2,3 with signs.
    Only the displayed coordinates need to round-trip. -/
theorem transport (f g : Int -> Int)
    (hf : forall a, f (-a) = -f a) (hg : forall a, g (-a) = -g a)
    (x y z : V) (hx : relabel f x = base)
    (hy : List.Mem (relabel f y) (partners base))
    (hz : List.Mem (relabel f z) (partners base))
    (rx : relabel g (relabel f x) = x)
    (ry : relabel g (relabel f y) = y)
    (rz : relabel g (relabel f z) = z) :
    Iff (readout (relabel f x) (relabel f y) = readout (relabel f x) (relabel f z))
        (samePair x y z = true) := by
  have key := onBase hy hz
  constructor
  next =>
    intro eq
    rw [hx] at eq
    have h := key.mp eq
    rw [<- hx] at h
    simpa only [rx, ry, rz] using preserve g hg h
  next =>
    intro h
    have e := preserve f hf h
    rw [hx] at e
    rw [hx]
    exact key.mpr e

end VacancyReading
#print axioms VacancyReading.transport
