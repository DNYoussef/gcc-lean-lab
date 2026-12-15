import Synergetics.WalkOrbits

/-!
# Finite certificates

A candidate table of values needs to pass a local recurrence check on
every canonical triple. No external generation algorithm is trusted.
-/

set_option autoImplicit false
namespace Synergetics.FCC

def reps (m : Nat) : List Key :=
  (List.range (2*m+1)).flatMap fun a =>
    (List.range (a+1)).flatMap fun b =>
      ((List.range (b+1)).filter fun c =>
        decide (a+b+c ≤ 3*m ∧ (a+b+c)%2 = m%2)).map fun c => (a,b,c)

theorem mem_reps (m : Nat) (k : Key) : k ∈ reps m ↔ Canonical m k := by
  obtain ⟨a,b,c⟩ := k
  simp only [reps, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    List.mem_range, Prod.mk.injEq, Canonical]
  constructor
  · rintro ⟨x,hx,y,hy,z,⟨hz,hle,he⟩,rfl,rfl,rfl⟩
    exact ⟨by omega,by omega,by omega,hle,he⟩
  · rintro ⟨hc,hb,ha,hle,he⟩
    exact ⟨a,by omega,b,by omega,c,⟨by omega,hle,he⟩,rfl,rfl,rfl⟩

private theorem nodup_injective {l : List Key} {f : Key → Nat} (h : (l.map f).Nodup)
    {a b : Key} (ha : a ∈ l) (hb : b ∈ l) (eq : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons v l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl|ha₁ <;> rcases List.mem_cons.mp hb with rfl|hb₁
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨b,hb₁,eq.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨a,ha₁,eq⟩))
    · exact ih h.2 ha₁ hb₁

def next (m : Nat) (f : Key → Nat) (k : Key) : Nat :=
  (moves.map fun d =>
    let y := key (shift (point k) d)
    if Canonical m y then f y else 0).sum

def Correct (m t : Nat) (f : Key → Nat) : Prop :=
  ∀ k, Canonical m k → f k = quotient m t k

theorem start (m : Nat) : Correct m 0 (fun _ => 1) := by
  intro k hk
  simp only [quotient, if_pos hk]

def verifyStep (m : Nat) (f g : Key → Nat) : Bool :=
  (reps m).all fun k => g k == next m f k

theorem acceptStep {m t : Nat} {f g : Key → Nat} (h : Correct m t f)
    (ok : verifyStep m f g = true) : Correct m (t+1) g := by
  intro k hk
  have e : g k = next m f k := eq_of_beq (List.all_eq_true.mp ok k ((mem_reps m k).mpr hk))
  rw [e, quotient, if_pos hk]
  unfold next
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  dsimp only
  split
  · exact h _ (by assumption)
  · rename_i hno
    cases t <;> rw [quotient, if_neg hno]

theorem acceptFinal {m : Nat} {f : Key → Nat} (hm : 0 < m)
    (h : Correct m (depth m) f) (ok : ((reps m).map f).Nodup) : Sharp m := by
  refine (sharp_iff hm).mpr ?_
  intro p q hp hq he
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
