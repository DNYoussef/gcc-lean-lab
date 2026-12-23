import GlobalRecovery

/-! Classical side information and erasure coding on a triangle.
Each edge stores one packet accessible to its endpoints. -/
set_option autoImplicit false
namespace Observer.TriangleStorage
open Fuller.Belief Recovery

variable {W R Y : Type} (can : W -> R -> Prop) (goal : W -> Y)

def Reads {i j : Nat} (a : R -> W -> Packet i) (b : R -> W -> Packet j) :=
  Exists fun read : R -> Packet i -> Packet j -> Y =>
    forall w r, can w r -> read r (a r w) (b r w) = goal w

def Stores (i j k : Nat) :=
  Exists fun a : R -> W -> Packet i => Exists fun b : R -> W -> Packet j =>
    Exists fun c : R -> W -> Packet k =>
      Reads can goal a b /\ Reads can goal a c /\ Reads can goal b c

private theorem combine {i j : Nat} {a : R -> W -> Packet i} {b : R -> W -> Packet j}
    (h : Reads can goal a b) : Shared can goal (i+j) := by
  cases h
  rename_i read ok
  refine Exists.intro (fun r w => Fin.append (a r w) (b r w))
    (Exists.intro (fun r f => read r (fun t => f (Fin.castAdd j t))
      (fun t => f (Fin.natAdd i t))) ?_)
  intro w r hw
  simpa only [Fin.append_left, Fin.append_right] using ok w r hw

/-- A single encoder works at all three corners. Any two packets determine
the answer. Each corner receives both its incident packets intact. -/
theorem balanced (k : Nat) : Stores can goal k k k <-> Shared can goal (k+k) := by
  constructor
  . intro h
    cases h
    rename_i a ha
    cases ha
    rename_i b hb
    cases hb
    rename_i c hc
    exact combine can goal hc.1
  intro h
  cases h
  rename_i send hs
  cases hs
  rename_i read ok
  let a := fun r w (t : Fin k) => send r w (Fin.castAdd k t)
  let b := fun r w (t : Fin k) => send r w (Fin.natAdd k t)
  let plus := fun (u v : Packet k) t => Bool.xor (u t) (v t)
  have left (u v : Packet k) : plus u (plus u v) = v := by
    funext t
    dsimp [plus]
    cases u t <;> cases v t <;> rfl
  have right (u v : Packet k) : plus v (plus u v) = u := by
    funext t
    dsimp [plus]
    cases u t <;> cases v t <;> rfl
  have eq (r : R) (w : W) : Fin.append (a r w) (b r w) = send r w :=
    Fin.append_castAdd_natAdd
  refine Exists.intro a (Exists.intro b (Exists.intro (fun r w => plus (a r w) (b r w))
    (And.intro (Exists.intro (fun r u v => read r (Fin.append u v)) ?_)
      (And.intro (Exists.intro (fun r u z => read r (Fin.append u (plus u z))) ?_)
        (Exists.intro (fun r v z => read r (Fin.append (plus v z) v)) ?_)))))
  all_goals
    intro w r hw
    simp only [left, right, eq, ok w r hw]

/-- When the record identifies a candidate pair, one bit per edge works
for every population size. Hiding the pair from the encoder forces the
incident packets at even one corner to identify the entire population. -/
theorem pair_contrast (n k : Nat) (hn : 0 < n) :
    (Stores (@pair (Fin (2^n))) id k k k <-> 1 <= k) /\
    (Blind (@pair (Fin (2^n))) id (k+k) <-> n <= k+k) := by
  have big : 1 < 2^n := Nat.one_lt_two_pow hn.ne'
  let x : Fin (2^n) := Fin.mk 0 (by omega)
  let y : Fin (2^n) := Fin.mk 1 big
  have ne : Ne x y := by
    intro eq
    have z : (0 : Nat) = 1 := congrArg Fin.val eq
    omega
  rw [balanced, pair_shared x y ne, pair_cost]
  omega

variable [Nonempty Y]

/-- The cost depends on distinct answers still possible after the shared record. -/
theorem criterion (k : Nat) : Stores can goal k k k <->
    forall r, Finite (Answers can goal r) /\ Nat.card (Answers can goal r) <= 2^(k+k) :=
  (balanced can goal k).trans (shared_iff can goal (k+k))

/-- Edge lengths x,y,z obey the triangle inequalities. A single record
with at least 2^n answers forces a cost of at least n half-perimeters. -/
theorem perimeter {i j k n : Nat} (h : Stores can goal i j k)
    (r : R) (size : 2^n <= Nat.card (Answers can goal r))
    (x y z : Real) (hx : x <= y+z) (hy : y <= x+z) (hz : z <= x+y) :
    n*(x+y+z)/2 <= i*x + j*y + k*z := by
  cases h
  rename_i a ha
  cases ha
  rename_i b hb
  cases hb
  rename_i c hc
  have cut (m : Nat) (hm : Shared can goal m) : (n : Real) <= m := by
    have p := size.trans (((shared_iff can goal m).mp hm r).2)
    exact_mod_cast (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p
  have ab := cut _ (combine can goal hc.1)
  have ac := cut _ (combine can goal hc.2.1)
  have bc := cut _ (combine can goal hc.2.2)
  push_cast at ab ac bc
  linarith only [mul_le_mul_of_nonneg_right ab (sub_nonneg.mpr hz),
    mul_le_mul_of_nonneg_right ac (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_right bc (sub_nonneg.mpr hx)]

end Observer.TriangleStorage
