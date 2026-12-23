import Discovery.Faults
import Synergetics.VacancyHistory

/-! Recovering a single vacancy at every scale. Walk totals are the original
natural numbers cast to reals. Round zero supplies the gain reference.

What is proved, in plain words. A finite face-centred cubic crystal of scale m is a graph whose
vertices are the sites and whose edges are nearest-neighbour contacts (`Synergetics.Vacancy.crystal`).
One site p is removed. At round i the instrument reports `deleted m p i`, the total number of
walks of length i in the remaining graph, cast to a nonnegative real number (`signal`). A reading
may have relative error eps, the overall gain is unknown, and readings may be lost or corrupted
(`Discovery.Collision`: the two explanations share at most e erased slots and each ignores at most
t corrupted slots of its own, so the trim test omits at most e + 2t slots). The goal is to tell
which site was removed, up to the symmetry of the
crystal (`key`, `SameOrbit`).
* `clean_iff` assumes a positive scale m and two sites inside the crystal.
  Observe every round from 0 through n with zero relative noise, no erasures
  and no corruptions. Even with an unknown positive gain, the records are
  confusable exactly when the integer histories agree (`SameDeletion`).
* `orbit_iff`: for m > 0, reading every round up to the sharp depth `depth m`, each repeated r
  times with e + 2t < r, two sites collide (at noise zero) iff they are in the same symmetry orbit.
* `terminal_necessary`: for m > 0 and eps >= 0, an identifying schedule whose slots all read
  rounds at most `depth m` must read round `depth m` in more than e + 2t slots.
* `replication_iff`: for m > 0, schedules of the form "rounds 0..n, r copies each" with n at most
  the sharp depth and no ordinary noise identify the vacancy iff n equals the depth and e + 2t < r.

Idea of the argument. Round 0 counts the remaining sites, which is the same number for every
deleted site. A positive gain c with c times that number equal to itself must be 1, so the gain
is pinned down by round 0 and `clean_iff` reduces to equality of the integer histories. Equality
of these histories up to the depth is equivalent to equality of the site keys
(`Synergetics.Vacancy.deletion_iff_key`), and strictly before the depth some pair of different
keys still agrees (`Synergetics.Vacancy.deletion_sharp`). Repeating each reading r times with
r > e + 2t leaves at least one intact copy of every reading (`Discovery.copies_iff`). For
`terminal_necessary`, if at most e + 2t slots read the last round, the trim test can omit them all
(using the shared erasure budget and the corruption budgets of both explanations); the remaining
readings agree for a pair of sites with different keys that cannot yet be told apart one round
earlier, so gain 1 gives a collision.

Comparison with the literature. Total walk counts of a graph with one vertex removed are related
to the walks of the intact graph by a classical identity: [Hagos2000] (Section 2, equation (2))
writes the generating function of all walks of G in terms of the one of G minus a vertex i, the
walks starting at i, and the closed walks at i (the paper credits the identity to earlier work).
The repetition argument is the usual repetition code, in which e erasures plus t errors are
tolerated when e + 2t is below the code distance r ([Blaum2019], Problem 1.1.3, Section 1.1).
The exact depth at which the walk totals of the deleted crystal identify the vacancy, and the
terminal-round budget, were not found stated in the sources consulted. No published proof was read
of these statements, so no route comparison is made.

References
[Hagos2000] E. M. Hagos, "The characteristic polynomial of a graph is reconstructible from the
  characteristic polynomials of its vertex-deleted subgraphs and their complements",
  Electron. J. Combin. 7 (2000) R12. Section 2, (2), p. 2.
  https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r12/pdf
[Blaum2019] M. Blaum, "A Short Course on Error-Correcting Codes",
  arXiv:1908.09903v1, 2019. Section 1.1, Problem 1.1.3 and its solution,
  PDF pp. 5-6. https://arxiv.org/pdf/1908.09903v1 -/
noncomputable section
open Finset GK.ShapeTest Synergetics.FCC Synergetics.FCC.History Synergetics.Vacancy
namespace Discovery.Crystal
variable {m n e t : ℕ} {p q : Point}

/-- The reading at round i when site p of the crystal of scale m is deleted: the number of walks
of length i in the remaining graph, as a real number. -/
def signal (m : ℕ) (p : Point) (i : ℕ) : ℝ := deleted m p i

/-- Readings are nonnegative: they are casts of natural numbers. -/
theorem signal_nonneg (m : ℕ) (p : Point) (i : ℕ) : 0 ≤ signal m p i :=
  Nat.cast_nonneg _

/-- If a second site q differs from the deleted site p, the round-0 reading (the number of
remaining sites) is positive, because q itself survives. -/
private theorem first_pos (hq : Inside m q) (ne : q ≠ p) : 0 < signal m p 0 := by
  have qin := (mem_crystal m q).mpr hq
  -- At round 0 the total counts one walk for each remaining site; q is remaining, so the sum is
  -- positive.
  have h : 0 < deleted m p 0 := by
    unfold deleted Graph.remaining
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨q,qin,by simp [Graph.avoid,ne]⟩
  unfold signal
  exact_mod_cast h

/-- Even without known gain, the unaltered integer histories distinguish
precisely the same pairs as the original test. This includes short prefixes. Statement: for
m > 0 and two sites of the crystal, the readings of rounds 0..n are confusable at noise zero iff
the deleted histories agree in rounds 0..n (`SameDeletion`). -/
theorem clean_iff (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) :
    Confusable (range (n+1)) (signal m p) (signal m q) 0 ↔ SameDeletion m n p q := by
  constructor
  · rintro ⟨c,_,y,hy⟩
    by_cases eq : p = q
    · subst q
      exact fun _ _ => rfl
    -- At zero noise both error bounds vanish at every observed round i <= n, so y i = x i and
    -- y i = c * z i on that prefix, giving x i = c * z i there.
    have rel (i : ℕ) (hi : i ≤ n) : signal m p i = c * signal m q i := by
      have h := hy i (mem_range.mpr (by omega))
      simp only [zero_mul,abs_nonpos_iff,sub_eq_zero] at h
      exact h.1.symm.trans h.2
    -- There is one length-zero walk rooted at each site of the intact crystal; `deletion_iff_walks`
    -- transfers the equality of those rooted counts to equality of the deleted totals at round 0.
    have h0 := (deletion_iff_walks hm hp hq 0).mpr
      (by intro i hi; have : i = 0 := (by omega); simp [this,walks,hp,hq]) 0 (le_refl _)
    have equal : signal m p 0 = signal m q 0 := by unfold signal; rw [h0]
    have pos := first_pos hp eq
    -- The common round-0 count is positive because the other site survives; cancelling it from
    -- c * signal m q 0 = signal m q 0 gives c = 1.
    have hc : c = 1 := by
      apply mul_right_cancel₀ pos.ne'
      rw [one_mul,← rel 0 (Nat.zero_le n),equal]
    -- With c = 1 the relation says the two histories are equal; cast back to naturals.
    intro i hi
    have r := rel i hi
    rw [hc,one_mul] at r
    unfold signal at r
    exact_mod_cast r
  -- Equal histories give a common record with gain 1; here eps = 0, so the exact record meets
  -- both error bounds (`proportional`).
  · intro h
    apply proportional (c := 1) le_rfl (fun i _ => signal_nonneg m p i) one_pos
    intro i hi
    rw [one_mul,signal,signal,h i (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- Uniform replication at the sharp geometric depth. Statement: for m > 0 and two sites inside
the crystal, read rounds 0 up to the depth `depth m`, each r times, with e + 2t < r. Then the two
sites give colliding records (noise zero) iff they lie in the same symmetry orbit. -/
theorem orbit_iff {r : ℕ} (hm : 0 < m) (hp : Inside m p) (hq : Inside m q)
    (hr : e + 2*t < r) :
    Collision (range (depth m+1) ×ˢ (univ : Finset (Fin r)))
      (fun i => signal m p i.1) (fun i => signal m q i.1) 0 e t ↔ SameOrbit m p q := by
  -- At most e + 2t copy indices can occur among the trimmed slots; since r is larger, one copy
  -- index is untouched across all rounds (`copies_iff`). Restrict to that copy and use `clean_iff`
  -- at n = depth m to get equality of the histories.
  rw [copies_iff hr le_rfl (fun i _ => signal_nonneg m p i)
    (fun i _ => signal_nonneg m q i),clean_iff hm hp hq]
  -- Histories up to the depth agree iff the sites are in one orbit.
  exact deletion_iff_orbit hm hp hq

/-- A schedule may repeat a given walk length at arbitrary slots. A schedule is a finite set s of
slots with a round number for each slot. It identifies the vacancy if, whenever the records of two
sites collide, the two sites have the same key. -/
def Identifies {ι : Type*} [DecidableEq ι] (m : ℕ) (s : Finset ι) (round : ι → ℕ)
    (ε : ℝ) (e t : ℕ) : Prop :=
  ∀ p q, Inside m p → Inside m q →
    Collision s (fun i => signal m p (round i)) (fun i => signal m q (round i)) ε e t →
      key p = key q

/-- Any identifying schedule ending by the earliest possible depth must
invest strictly more than the entire fault budget at that last round. Statement: for m > 0 and
eps >= 0, an identifying schedule whose slots all read rounds at most `depth m` has more than
e + 2t slots reading round `depth m`. Reason: if at most e + 2t
slots read the last round, the trim test can omit them all; the remaining readings are of rounds
strictly before the depth, where some two sites with different keys still agree, so the schedule
cannot be identifying. -/
theorem terminal_necessary {ι : Type*} [DecidableEq ι] {s : Finset ι} {round : ι → ℕ}
    {ε : ℝ} (hm : 0 < m) (he : 0 ≤ ε) (h : ∀ i ∈ s, round i ≤ depth m)
    (H : Identifies m s round ε e t) :
    e + 2*t < (s.filter fun i => round i = depth m).card := by
  by_contra! small
  have pos : 0 < depth m := by unfold depth; omega
  -- By `deletion_sharp`, agreement through depth m - 1 does not force equal keys. We show that
  -- any pair agreeing through depth m - 1 collides on the schedule, so identification would
  -- force their keys to be equal, a contradiction.
  apply (deletion_sharp hm).2 (depth m - 1) (by omega)
  intro p q hp hq prev
  apply H p q hp hq
  -- A collision means: discard at most e + 2t slots, be confusable on the rest.
  rw [collision_iff_trim he (fun i _ => signal_nonneg m p (round i))
    (fun i _ => signal_nonneg m q (round i))]
  -- Discard the slots reading the last round (there are at most e + 2t of them). On every other
  -- slot the two signals are equal (round before the depth, `prev`), so gain 1 works.
  refine ⟨_,small,proportional he (fun i _ => signal_nonneg m p (round i)) one_pos ?_⟩
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  have ne : round i ≠ depth m := fun e' => b (mem_filter.mpr ⟨a,e'⟩)
  have hh := h i a
  simp only [one_mul,signal,prev (round i) (by omega)]

/-- At zero ordinary noise, both the depth and the uniform replication
threshold are necessary and sufficient, for prefixes up to the first sharp depth. Statement: for
m > 0 and n at most `depth m`, the schedule "every round 0..n, r copies of each" identifies the
vacancy at zero ordinary noise iff n = depth m and e + 2t < r. -/
theorem replication_iff {r : ℕ} (hm : 0 < m) (hn : n ≤ depth m) :
    Identifies m (range (n+1) ×ˢ (univ : Finset (Fin r))) Prod.fst 0 e t ↔
      n = depth m ∧ e + 2*t < r := by
  have sub (i : ℕ × Fin r) (hi : i ∈ range (n+1) ×ˢ (univ : Finset (Fin r))) :
      i.1 ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hi).1)
  constructor
  · intro H
    -- `terminal_necessary`: more than e + 2t slots read the round depth m.
    have req := terminal_necessary hm le_rfl (fun i hi => (sub i hi).trans hn) H
    -- Some slot reads round depth m, and every round is at most n, so n is at least the depth.
    have eq : n = depth m := by
      obtain ⟨i,hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) req)
      obtain ⟨ai,bi⟩ := mem_filter.mp hi
      exact le_antisymm hn (bi ▸ sub i ai)
    refine ⟨eq,lt_of_lt_of_le req ?_⟩
    -- The slots reading the last round are among the r copies of that one round: at most r.
    have inc : ((range (n+1) ×ˢ (univ : Finset (Fin r))).filter
        fun i => i.1 = depth m) ⊆ {depth m} ×ˢ (univ : Finset (Fin r)) := by
      intro i hi
      exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hi).2,mem_univ _⟩
    simpa using card_le_card inc
  -- Sufficiency: with n = depth and e + 2t < r, a collision gives equal histories (copies_iff
  -- and `clean_iff`), hence equal keys (`deletion_iff_key`).
  · rintro ⟨rfl,hr⟩ p q hp hq H
    rw [copies_iff hr le_rfl (fun i _ => signal_nonneg m p i)
      (fun i _ => signal_nonneg m q i), clean_iff hm hp hq] at H
    exact (deletion_iff_key hm hp hq).mp H
end Discovery.Crystal
