import Connections.MovingScale
import Mathlib.Tactic.NormNum

/-! Why `allWinners` in `Connections.MovingScale` asks for its hypotheses.

Each `..._needed` theorem gives explicit columns on two or three keys for which every
other hypothesis of `allWinners` holds and its conclusion fails. In each example the second
and third columns are zero, so the first column alone decides the worst loss. The three
columns play the same part in `allWinners`, so each example can be moved to another column.

`allWinners_of_wide` is a positive result: the bound of the representative by b is only
needed in a column where b equals left. -/
namespace Connections.MovingScale

variable {K : Type}

/-- A column with final range 0 to 1 and protected range 0 to b. Every lower estimate
equals the value. -/
def unit (b : Real) (hb : 0 <= b /\ b <= 1) (v : K -> Real)
    (hv : forall k, 0 <= v k /\ v k <= 1) : Column K where
  left := 0
  lo := 0
  a := 0
  b := b
  hi := 1
  right := 1
  h1 := le_refl _
  h2 := le_refl _
  h3 := hb.1
  h4 := hb.2
  h5 := le_refl _
  value := v
  optimistic := v
  inside := fun k => (hv k).1
  below := fun k => (hv k).2
  valid := fun _ => le_refl _

/-- The zero column, with protected range 0 to 0. -/
def zero (K : Type) : Column K :=
  unit 0 (by norm_num) (fun _ => 0) (fun _ => by norm_num)

private theorem loss_unit (b : Real) (hb) (v : K -> Real) (hv) (k : K) :
    loss (unit b hb v hv) k = v k := by
  simp [loss, scale, unit]

private theorem low_unit (b : Real) (hb) (v : K -> Real) (hv) (k : K) :
    low (unit b hb v hv) k = v k := by
  simp [low, lower, scale, unit, (hv k).1]

private theorem high_zero (hb) (v : K -> Real) (hv) (k : K) :
    high (unit 0 hb v hv) k = 0 := by
  simp [high, upper, scale, unit]

private theorem high_one (hb) (v : K -> Real) (hv) (k : K) :
    high (unit 1 hb v hv) k = v k := by
  simp [high, upper, scale, unit, (hv k).2]

/-- Keys 0 and 1 have value 0 and key 2 has value 1. The protected range is 0 to 0. -/
def twins : Column (Fin 3) :=
  unit 0 (by norm_num) (fun k => if k = 2 then 1 else 0)
    (fun k => by dsimp only; split_ifs <;> norm_num)

/-- Agreement on the tie breaker cannot be dropped. Keys 0 and 1 are kept and agree on all
three values, the representative 0 is within b in each column, and the gap to key 2 is
strict. Key 1 has the larger tie breaker, so it is kept without being a winner. -/
theorem tie_needed :
    let p := twins
    let z := zero (Fin 3)
    let tie : Fin 3 -> Nat := fun k => if k = 1 then 1 else 0
    let keep : Fin 3 -> Prop := fun k => Not (k = 2)
    (p.value 0 <= p.b /\ z.value 0 <= z.b) /\
    (forall x, keep x -> p.value x = p.value 0 /\ z.value x = z.value 0) /\
    (forall y, Not (keep y) -> worst p z z high 0 < worst p z z low y) /\
    Not (forall x, Winner p z z tie x <-> keep x) := by
  intro p z tie keep
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . simp [p, z, twins, zero, unit]
  . intro x hx
    simp only [keep] at hx
    simp [p, z, twins, zero, unit, hx]
  . intro y hy
    simp only [keep, not_not] at hy
    simp [p, z, twins, zero, worst, high_zero, low_unit, hy]
  . intro h
    have w := ((h 1).mpr (by simp [keep]) 0).2
    simp [p, z, tie, twins, zero, worst, loss_unit] at w

/-- The same columns with a constant tie breaker: now both kept keys win. Compared with
`tie_needed`, only the tie breaker of key 1 has changed. -/
theorem tie_constant (x : Fin 3) :
    Winner twins (zero (Fin 3)) (zero (Fin 3)) (fun _ => (0 : Nat)) x <-> Not (x = 2) := by
  refine allWinners _ _ _ _ (fun k => Not (k = 2)) 0 ?_ ?_ ?_ ?_ ?_ x
  . simp [twins, unit]
  . simp [zero, unit]
  . simp [zero, unit]
  . intro x hx
    simp [twins, zero, unit, hx]
  . intro y hy
    simp only [not_not] at hy
    simp [twins, zero, worst, high_zero, low_unit, hy]

/-- Agreement on the values cannot be dropped. Keys 0 and 1 are kept and share the tie
breaker, the representative 0 is within b in each column, and the gap to key 2 is strict.
Key 1 has first value 1/2 against 0, so it is kept without being a winner. The kept keys
still agree in the other two columns. -/
theorem value_needed :
    let p : Column (Fin 3) := unit 0 (by norm_num)
      (fun k => if k = 0 then 0 else if k = 1 then 1/2 else 1)
      (fun k => by dsimp only; split_ifs <;> norm_num)
    let z := zero (Fin 3)
    let tie : Fin 3 -> Nat := fun _ => 0
    let keep : Fin 3 -> Prop := fun k => Not (k = 2)
    (p.value 0 <= p.b /\ z.value 0 <= z.b) /\
    (forall x, keep x -> z.value x = z.value 0 /\ tie x = tie 0) /\
    (forall y, Not (keep y) -> worst p z z high 0 < worst p z z low y) /\
    Not (forall x, Winner p z z tie x <-> keep x) := by
  intro p z tie keep
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . simp [p, z, zero, unit]
  . intro x _
    simp [z, tie, zero, unit]
  . intro y hy
    simp only [keep, not_not] at hy
    simp [p, z, zero, worst, high_zero, low_unit, hy]
  . intro h
    have w := ((h 1).mpr (by simp [keep]) 0).1
    simp [p, z, zero, worst, loss_unit] at w
    norm_num at w

/-- Strictness of the gap cannot be dropped. Only the key `true` is kept, it is within b in
each column, and the gap condition holds with <= in place of <. The key `false` has the same
values and the same tie breaker, so it is a winner outside the kept set. -/
theorem strict_needed :
    let p : Column Bool := unit 1 (by norm_num) (fun _ => 1/2) (fun _ => by norm_num)
    let z := zero Bool
    let tie : Bool -> Nat := fun _ => 0
    let keep : Bool -> Prop := fun k => k = true
    (p.value true <= p.b /\ z.value true <= z.b) /\
    (forall x, keep x -> p.value x = p.value true /\ z.value x = z.value true /\
      tie x = tie true) /\
    (forall y, Not (keep y) -> worst p z z high true <= worst p z z low y) /\
    Not (forall x, Winner p z z tie x <-> keep x) := by
  intro p z tie keep
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . simp only [p, z, zero, unit]
    norm_num
  . intro x _
    simp [p, z, tie, zero, unit]
  . intro y _
    simp [p, z, zero, worst, high_zero, high_one, low_unit]
  . intro h
    have w := (h false).mp (fun y => by simp [p, z, tie, zero, worst, loss_unit])
    simp [keep] at w

/-- The bound of the representative by b cannot be dropped outright. Only the key `true` is
kept, it is within b in the last two columns, and the gap is strict. In the first column b and
left are both 0 and the representative has value 1, so its upper estimate is the value 0 that
`scale` assigns to a constant range while its loss is 1. The key `false` has loss 1/2 and
beats it. -/
theorem bound_needed :
    let p : Column Bool := unit 0 (by norm_num) (fun k => if k = true then 1 else 1/2)
      (fun k => by dsimp only; split_ifs <;> norm_num)
    let z := zero Bool
    let tie : Bool -> Nat := fun _ => 0
    let keep : Bool -> Prop := fun k => k = true
    z.value true <= z.b /\
    (forall x, keep x -> p.value x = p.value true /\ z.value x = z.value true /\
      tie x = tie true) /\
    (forall y, Not (keep y) -> worst p z z high true < worst p z z low y) /\
    Not (forall x, Winner p z z tie x <-> keep x) := by
  intro p z tie keep
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . simp [z, zero, unit]
  . intro x hx
    simp only [keep] at hx
    simp [hx]
  . intro y hy
    simp only [keep, Bool.not_eq_true] at hy
    simp [p, z, zero, worst, high_zero, low_unit, hy]
  . intro h
    have w := ((h true).mpr rfl false).1
    simp [p, z, zero, worst, loss_unit] at w
    norm_num at w

private theorem low_le_one (d : Column K) (y : K) : low d y <= 1 := by
  have h : d.optimistic y <= d.right := ((d.valid y).trans (d.below y)).trans d.h5
  have w : d.a <= d.right := (d.h3.trans d.h4).trans d.h5
  apply max_le zero_le_one
  unfold scale
  split_ifs with e
  . exact zero_le_one
  . exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne w (Ne.symm e)))).mpr (by linarith)

/-- When b differs from left, an upper estimate below 1 already places the value within b. -/
private theorem bound_of_high (d : Column K) (k : K) (h : d.b = d.left -> d.value k <= d.b)
    (hk : high d k < 1) : d.value k <= d.b := by
  by_cases e : d.b = d.left
  . exact h e
  have w : 0 < d.b - d.left :=
    sub_pos.mpr (lt_of_le_of_ne ((d.h1.trans d.h2).trans d.h3) (Ne.symm e))
  have s := (min_lt_iff.mp hk).resolve_left (lt_irrefl _)
  rw [scale, if_neg e, div_lt_one w] at s
  linarith

/-- `allWinners` with a weaker bound hypothesis: the representative has to be within b only in
a column where b equals left. In any other column a value above b gives the upper estimate 1,
no lower estimate exceeds 1, and the strict gap then leaves no key outside the kept set.
The hypotheses `clones` and `gap` are those of `allWinners`. -/
theorem allWinners_of_wide {T : Type} [LinearOrder T] (p q r : Column K) (tie : K -> T)
    (keep : K -> Prop) (k : K)
    (hp : p.b = p.left -> p.value k <= p.b) (hq : q.b = q.left -> q.value k <= q.b)
    (hr : r.b = r.left -> r.value k <= r.b)
    (clones : forall x, keep x -> p.value x = p.value k /\ q.value x = q.value k /\
      r.value x = r.value k /\ tie x = tie k)
    (gap : forall y, Not (keep y) -> worst p q r high k < worst p q r low y)
    (x : K) : Winner p q r tie x <-> keep x := by
  by_cases out : Exists fun y => Not (keep y)
  . apply Exists.elim out
    intro y hy
    have h : worst p q r high k < 1 := lt_of_lt_of_le (gap y hy)
      (max_le (low_le_one p y) (max_le (low_le_one q y) (low_le_one r y)))
    have h1 := max_lt_iff.mp h
    have h2 := max_lt_iff.mp h1.2
    exact allWinners p q r tie keep k (bound_of_high p k hp h1.1) (bound_of_high q k hq h2.1)
      (bound_of_high r k hr h2.2) clones gap x
  . have all (y : K) : keep y := by_contra fun h => out (Exists.intro y h)
    refine iff_of_true (fun y => ?_) (all x)
    have hx := clones x (all x)
    have hy := clones y (all y)
    simp [worst, loss, hx, hy]

end Connections.MovingScale
