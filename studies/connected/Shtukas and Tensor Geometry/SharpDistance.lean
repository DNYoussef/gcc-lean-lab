import Determined
import UpperDistance
import NestedDistance

/- The quantifier over laws is essential. Each point of the interval can
   be attained by a global law. Values on different pairs cannot be chosen
   independently. These are distances, before squaring. -/
namespace Reading

variable {X A B : Type} [Fintype X] [Nonempty X]

theorem sandwich (D : DistanceLaws) (f : X -> A) (g : X -> B) :
    entropyDistance.d f g <= D.d f g /\ D.d f g <= upperDistance.d f g := by
  refine And.intro ((Real.sqrt_le_left (D.nonneg f g)).mpr ?_) (upper_bound D f g)
  apply abs_le.mpr
  have swap := entropy_lower D g f
  rw [D.symm g f] at swap
  exact And.intro (by linarith only [swap]) (entropy_lower D f g)

theorem attainable (f : X -> A) (g : X -> B) (r : Real) :
    (Exists fun D : DistanceLaws => D.d f g = r) <->
    entropyDistance.d f g <= r /\ r <= upperDistance.d f g := by
  constructor
  . intro h
    refine h.elim fun D e => ?_
    rw [<- e]
    exact sandwich D f g
  . intro h
    let a := entropyDistance.d f g
    let b := upperDistance.d f g
    change a <= r /\ r <= b at h
    by_cases eq : a = b
    . exact Exists.intro entropyDistance (le_antisymm h.1 (h.2.trans eq.ge))
    have pos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (h.1.trans h.2) eq)
    let p := (r - a) / (b - a)
    have lo : 0 <= p := div_nonneg (sub_nonneg.mpr h.1) pos.le
    have hi : p <= 1 := (div_le_one pos).mpr (by linarith only [h.2])
    refine Exists.intro (interpolate p lo hi entropyDistance upperDistance) ?_
    change (1-p)*a+p*b=r
    have cancel : p*(b-a)=r-a := by
      exact ((eq_div_iff pos.ne').mp (rfl : p = (r-a)/(b-a)))
    linarith only [cancel]

theorem agreement_iff (f : X -> A) (g : X -> B) :
    (forall D E : DistanceLaws, D.d f g = E.d f g) <->
    Or (forall x y, f x = f y -> g x = g y)
       (forall x y, g x = g y -> f x = f y) := by
  constructor
  . exact fun all => (forced_iff f g).mp (all entropyDistance upperDistance)
  . intro h D E
    rcases h with fg | gf
    . exact nested_agreement D f g E fg
    . rw [D.symm f g, E.symm f g]
      exact nested_agreement D g f E gf

/-- Neither coordinate determines the other. -/
theorem rows_columns :
    Ne (entropyDistance.d (@Prod.fst Bool Bool) Prod.snd)
       (upperDistance.d (@Prod.fst Bool Bool) Prod.snd) := by
  intro h
  rcases (forced_iff (@Prod.fst Bool Bool) Prod.snd).mp h with a | b
  . exact Bool.false_ne_true (a (false,false) (false,true) rfl)
  . exact Bool.false_ne_true (b (false,false) (true,false) rfl)

#print axioms sandwich
#print axioms attainable
#print axioms agreement_iff
#print axioms rows_columns
end Reading
