import Synergetics.WalkOrbits

/-!
# Finite certificates

A candidate table of values needs to pass a local recurrence check on
every canonical triple. No external generation algorithm is trusted.

A row has one entry per sorted triple. For each triple `next` sums
the old entries at the destinations of the twelve moves, counting
repeated keys repeatedly. This is the weighted quotient convention
of [DalyEtAl2019], p. 725, Definition 5 and Remark 6.

Only values on canonical triples matter. Starting with ones, each
successful `acceptStep` proves the next row correct. At positive
scale, `acceptFinal` needs both correctness at the prescribed depth
and distinct entries there. These implications alone supply no
table and make no assertion that every scale passes the last test.

References
[DalyEtAl2019] Kathleen Daly, Colin Gavin, Gabriel Montes de Oca, Diana Ochoa, Elizabeth
Stanhope and Sam Stewart.
Orbigraphs: A graph-theoretic analog to Riemannian orbifolds.
Involve 12, 721-736, 2019. doi:10.2140/involve.2019.12.721
-/

set_option autoImplicit false
namespace Synergetics.FCC

/-- Enumerate decreasing triples satisfying the cluster bounds and parity. -/
def reps (m : Nat) : List Key :=
  (List.range (2*m+1)).flatMap fun a =>
    (List.range (a+1)).flatMap fun b =>
      ((List.range (b+1)).filter fun c =>
        decide (a+b+c ≤ 3*m ∧ (a+b+c)%2 = m%2)).map fun c => (a,b,c)

/-- A triple occurs in the enumeration exactly when it is canonical. -/
theorem mem_reps (m : Nat) (k : Key) : k ∈ reps m ↔ Canonical m k := by
  obtain ⟨a,b,c⟩ := k
  simp only [reps, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    List.mem_range, Prod.mk.injEq, Canonical]
  -- Convert the three range bounds to the ordering and size conditions in both directions.
  constructor
  · rintro ⟨x,hx,y,hy,z,⟨hz,hle,he⟩,rfl,rfl,rfl⟩
    exact ⟨by omega,by omega,by omega,hle,he⟩
  · rintro ⟨hc,hb,ha,hle,he⟩
    exact ⟨a,by omega,b,by omega,c,⟨by omega,hle,he⟩,rfl,rfl,rfl⟩

/-- Distinct mapped values force two list members with equal images to coincide. -/
private theorem nodup_injective {l : List Key} {f : Key → Nat} (h : (l.map f).Nodup)
    {a b : Key} (ha : a ∈ l) (hb : b ∈ l) (eq : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons v l ih =>
    -- A head and a tail entry cannot share their image.
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl|ha₁ <;> rcases List.mem_cons.mp hb with rfl|hb₁
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨b,hb₁,eq.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨a,ha₁,eq⟩))
    · exact ih h.2 ha₁ hb₁

/-- Sum the previous row over the twelve moves, assigning zero to invalid destinations. -/
def next (m : Nat) (f : Key → Nat) (k : Key) : Nat :=
  (moves.map fun d =>
    let y := key (shift (point k) d)
    if Canonical m y then f y else 0).sum

/-- A row agrees with the quotient at every canonical key. -/
def Correct (m t : Nat) (f : Key → Nat) : Prop :=
  ∀ k, Canonical m k → f k = quotient m t k

/-- The constant row of ones is correct at time zero. -/
theorem start (m : Nat) : Correct m 0 (fun _ => 1) := by
  intro k hk
  simp only [quotient, if_pos hk]

/-- Check every canonical triple against the transition from the previous row. -/
def verifyStep (m : Nat) (f g : Key → Nat) : Bool :=
  (reps m).all fun k => g k == next m f k

/-- A successful transition check carries correctness forward by one step. -/
theorem acceptStep {m t : Nat} {f g : Key → Nat} (h : Correct m t f)
    (ok : verifyStep m f g = true) : Correct m (t+1) g := by
  intro k hk
  -- Read the Boolean check at the arbitrary canonical triple under consideration.
  have e : g k = next m f k := eq_of_beq (List.all_eq_true.mp ok k ((mem_reps m k).mpr hk))
  rw [e, quotient, if_pos hk]
  unfold next
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  dsimp only
  -- The input row is needed only for valid destinations. Otherwise the quotient vanishes.
  split
  · exact h _ (by assumption)
  · rename_i hno
    cases t <;> rw [quotient, if_neg hno]

/-- Correct and distinct values at the prescribed depth certify sharp separation at positive scale. -/
theorem acceptFinal {m : Nat} {f : Key → Nat} (hm : 0 < m)
    (h : Correct m (depth m) f) (ok : ((reps m).map f).Nodup) : Sharp m := by
  refine (sharp_iff hm).mpr ?_
  intro p q hp hq he
  -- Convert the two sites to listed keys so distinctness can be applied.
  have a := (key_valid _ _).mpr hp
  have b := (key_valid _ _).mpr hq
  apply nodup_injective ok ((mem_reps _ _).mpr a) ((mem_reps _ _).mpr b)
  rw [h _ a, h _ b, quotient_correct, quotient_correct, he]

/-- An unpacking function for proposed rows. Correctness is established by
checking every transition, without assuming any bounds on field widths. -/
def readRow (bits data : Nat) (k : Key) : Nat :=
  let a := k.1
  let b := k.2.1
  let address := a*(a+1)*(a+2)/6 + b*(b+1)/2 + k.2.2
  (data >>> (bits*address)) % (2^bits)

end Synergetics.FCC
