import Synergetics.WalkOrder

/-! # Exact remaining obligation for the scalar walk conjecture

For positive size and lengths at least the depth, compare the three prefix
sums of two sorted absolute triples at valid sites. Distinct comparable keys
have different counts. Only one orientation of each crossing pair remains.

On decreasing triples, `PrefixLE` is weak majorization as in
[Niezgoda2013], Definition 2.1, (1). The third comparison can
be strict. For a positive size and a length at least the depth,
WalkOrder already separates distinct comparable starts.

If neither triple is smaller in this order, their first two
coordinates cannot both agree. Use the first difference to
keep just one order of the pair. The equivalence in
`conjecture_iff_crossing` leaves a precise task, to separate
all such pairs by their single count at the depth.

References
[Niezgoda2013] Marek Niezgoda.
A review of selected topics in majorization theory.
Banach Center Publications 99, 2013. doi:10.4064/bc99-0-9
-/
set_option autoImplicit false
namespace Synergetics.FCC

/-- Compare all three prefix sums in stored order, with the smaller sums first.
On decreasing triples this is weak majorization. -/
def PrefixLE (p q : Key) : Prop :=
  p.1 ≤ q.1 ∧ p.1+p.2.1 ≤ q.1+q.2.1 ∧
  p.1+p.2.1+p.2.2 ≤ q.1+q.2.1+q.2.2

instance (p q : Key) : Decidable (PrefixLE p q) := by
  unfold PrefixLE
  infer_instance

/-- Incomparable triples, oriented by the first differing coordinate.
Incomparable triples always differ in one of their first two coordinates. -/
def Crossing (p q : Key) : Prop :=
  (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1)) ∧
    ¬PrefixLE p q ∧ ¬PrefixLE q p

instance (p q : Key) : Decidable (Crossing p q) := by
  unfold Crossing
  infer_instance

/-- The sole remaining scalar comparison, stated on the weighted quotient. -/
def CrossingSeparated (m t : Nat) : Prop :=
  ∀ p q : Key, Canonical m p → Canonical m q → Crossing p q →
    quotient m t p ≠ quotient m t q

variable {m t : Nat} {p q : Key}

/-- On a canonical key the quotient gives the ordinary count from its representative. -/
theorem quotient_on_key (hp : Canonical m p) (t : Nat) :
    quotient m t p = walks m t (point p) := by
  have h := quotient_correct m t (point p)
  rw [key_point hp] at h
  exact h

/-- At positive size from the depth onward, the quotient is strictly decreasing in
the prefix order on distinct canonical keys. -/
theorem quotient_prefix_strict (hm : 0 < m) (ht : depth m ≤ t)
    (hp : Canonical m p) (hq : Canonical m q)
    (hle : PrefixLE p q) (hne : p ≠ q) :
    quotient m t q < quotient m t p := by
  -- Replace both quotient values by ordinary walk counts at canonical representatives.
  rw [quotient_on_key hp,quotient_on_key hq]
  have ip := point_valid hp
  have iq := point_valid hq
  -- A common representative would give the same key on both sides.
  have neq : point q ≠ point p := by
    intro he
    have e := congrArg key he
    rw [key_point hp,key_point hq] at e
    exact hne e.symm
  unfold point at ip iq neq ⊢
  unfold Canonical at hp hq
  unfold PrefixLE at hle
  exact majorization_strict hm ht (by omega) (by omega) (by omega) ip
    (by omega) (by omega) (by omega) iq (by omega) (by omega) (by omega) neq

/-- Every incomparable pair has an orientation determined by its first two coordinates. -/
theorem crossing_or_reverse (h₁ : ¬PrefixLE p q) (h₂ : ¬PrefixLE q p) :
    Crossing p q ∨ Crossing q p := by
  unfold Crossing
  unfold PrefixLE at *
  omega

/-- At positive size from the depth onward, separating all sites by key reduces to crossing pairs. -/
theorem separates_iff_crossing (hm : 0 < m) (ht : depth m ≤ t) :
    Separates m t ↔ CrossingSeparated m t := by
  constructor
  · intro hs p q hp hq hc he
    rw [quotient_on_key hp,quotient_on_key hq] at he
    have e := hs _ _ (point_valid hp) (point_valid hq) he
    rw [key_point hp,key_point hq] at e
    subst q
    exact hc.2.1 ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  -- Pass from arbitrary starts with equal counts to their canonical keys.
  · intro h x y hx hy e
    have hp := (key_valid m x).mpr hx
    have hq := (key_valid m y).mpr hy
    have he : quotient m t (key x) = quotient m t (key y) := by
      rw [quotient_correct,quotient_correct,e]
    by_cases eq : key x = key y
    -- Strict comparison rules out both orders, leaving a crossing unless the keys agree.
    · exact eq
    have h₁ : ¬PrefixLE (key x) (key y) := fun le =>
      (Nat.ne_of_lt (quotient_prefix_strict hm ht hp hq le eq)) he.symm
    have h₂ : ¬PrefixLE (key y) (key x) := fun le =>
      (Nat.ne_of_lt (quotient_prefix_strict hm ht hq hp le (Ne.symm eq))) he
    rcases crossing_or_reverse h₁ h₂ with c | c
    · exact False.elim (h _ _ hp hq c he)
    · exact False.elim (h _ _ hq hp c he.symm)

/-- At positive size, sharpness is equivalent to separating crossing pairs at the proposed depth. -/
theorem sharp_iff_crossing (hm : 0 < m) :
    Sharp m ↔ CrossingSeparated m (depth m) :=
  (sharp_iff hm).trans (separates_iff_crossing hm (Nat.le_refl _))

/-- The scalar conjecture reduces to the crossing test at the depth for every positive size. -/
theorem conjecture_iff_crossing :
    Conjecture ↔ ∀ m, 0 < m → CrossingSeparated m (depth m) :=
  ⟨fun h m hm => (sharp_iff_crossing hm).mp (h m hm),
   fun h m hm => (sharp_iff_crossing hm).mpr (h m hm)⟩

end Synergetics.FCC
