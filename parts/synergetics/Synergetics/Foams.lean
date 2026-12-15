import Mathlib.Tactic.Tauto
import Synergetics.Boundary

/-!
# The periodic A15 incidence model for Weaire–Phelan cells

Coordinates in quarter-period units. We use the explicit length shell of
the A15 network, with squared separations 4, 5 and 6. Each neighboring
site labels a dual face. Consecutive sides are encoded by common-neighbor
links in this network. This is a combinatorial calculation. No assertion
about interfacial area or curved equilibrium surfaces is used.
-/
set_option autoImplicit false
namespace Synergetics.Foams

abbrev P := ℤ × ℤ × ℤ

def motif : List P :=
  [(0,0,0),(2,2,2),(0,2,1),(0,2,3),(2,1,0),(2,3,0),(1,0,2),(3,0,2)]

def reduce (p : P) : P := (p.1%4,p.2.1%4,p.2.2%4)

theorem periodic (p t : P) :
    reduce (p.1+4*t.1,p.2.1+4*t.2.1,p.2.2+4*t.2.2) = reduce p := by
  simp [reduce]

theorem motif_count : motif.Nodup ∧ motif.length = 8 ∧
    ∀ p ∈ motif, reduce p = p := by decide

def dist2 (p q : P) : ℤ :=
  (p.1-q.1)^2 + (p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2

def full : List ℤ := [-2,-1,0,1,2]
def box : List P := full.product (full.product full)

def near (p q : P) : Bool := decide (0 < dist2 p q ∧ dist2 p q ≤ 6)

def neighbors (p : P) : List P :=
  box.filter fun d => near 0 d && decide (reduce (p+d) ∈ motif)

private theorem bound {a : ℤ} (h : a^2 ≤ 6) : a ∈ full := by
  have h₁ : -2 ≤ a := by
    by_contra! g
    have : a ≤ -3 := by omega
    nlinarith
  have h₂ : a ≤ 2 := by
    by_contra! g
    have : 3 ≤ a := by omega
    nlinarith
  simp [full]
  omega

/-- A global distance cutoff is exhausted by the finite search box. -/
theorem complete (p d : P) :
    d ∈ neighbors p ↔ 0 < dist2 p (p+d) ∧ dist2 p (p+d) ≤ 6 ∧ reduce (p+d) ∈ motif := by
  have z : dist2 p (p+d) = dist2 0 d := by simp [dist2]
  rw [z, neighbors, List.mem_filter]
  simp only [near, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.2.1.1,h.2.1.2,h.2.2⟩
  rintro ⟨a,b,c⟩
  refine ⟨?_,⟨a,b⟩,c⟩
  simp only [dist2,Prod.fst_zero,Prod.snd_zero,zero_sub,neg_sq] at b
  have h₁ := sq_nonneg d.1
  have h₂ := sq_nonneg d.2.1
  have h₃ := sq_nonneg d.2.2
  rcases d with ⟨x,y,u⟩
  change (x,y,u) ∈ full ×ˢ (full ×ˢ full)
  rw [List.mem_product,List.mem_product]
  exact ⟨bound (by linarith),bound (by linarith),bound (by linarith)⟩

theorem neighbors_reduce (p : P) : neighbors p = neighbors (reduce p) := by
  have equiv (d : P) : reduce (p+d) = reduce (reduce p+d) := by
    simp [reduce,Int.emod_add_emod]
  simp only [neighbors,equiv]

/-- A face has as many sides as there are common neighbors of its two cells. -/
def link (l : List P) (d : P) : List P := l.filter (near d)

def incidence (p : P) (k : ℕ) : ℕ :=
  let l := neighbors p
  (l.filter fun d => (link l d).length == k).length

/-- Each edge in a link has two continuations, and no three link
vertices form a triangle. With five or six vertices this gives a cycle. -/
def cycleTest (l : List P) : Bool :=
  l.all fun d =>
    let u := link l d
    u.length == 2 && u.all (fun q => (link u q).isEmpty)

def localCheck (p : P) : Bool :=
  let l := neighbors p
  decide l.Nodup && l.all fun d =>
    let ring := link l d
    (ring.length == 5 || ring.length == 6) && cycleTest ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem dual_links : ∀ p ∈ motif, localCheck p = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem dual_counts :
    motif.map (fun p => ((neighbors p).length, incidence p 5, incidence p 6)) =
    [(12,12,0),(12,12,0),(14,12,2),(14,12,2),
     (14,12,2),(14,12,2),(14,12,2),(14,12,2)] := by decide +kernel

theorem every_site {p : P} (h : reduce p ∈ motif) :
    localCheck p = true ∧ incidence p 5 = 12 ∧
      (((neighbors p).length = 12 ∧ incidence p 6 = 0) ∨
       ((neighbors p).length = 14 ∧ incidence p 6 = 2)) := by
  have m := List.mem_map_of_mem (f := fun x => ((neighbors x).length,incidence x 5,incidence x 6)) h
  rw [dual_counts] at m
  have c := dual_links _ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
  unfold localCheck at c ⊢
  unfold incidence
  unfold incidence at m
  rw [neighbors_reduce p]
  exact ⟨c, by tauto⟩

/-- The face incidences per eight cells. Each interface belongs to two cells. -/
theorem motif_totals :
    (motif.map (fun p => (neighbors p).length)).sum = 108 ∧
    (motif.map (fun p => incidence p 5)).sum = 96 ∧
    (motif.map (fun p => incidence p 6)).sum = 12 := by
  have a := congrArg (fun l : List (ℕ × ℕ × ℕ) => (l.map Prod.fst).sum) dual_counts
  have b := congrArg (fun l : List (ℕ × ℕ × ℕ) => (l.map fun p => p.2.1).sum) dual_counts
  have c := congrArg (fun l : List (ℕ × ℕ × ℕ) => (l.map fun p => p.2.2).sum) dual_counts
  simp only [List.map_map] at a b c
  exact ⟨a,b,c⟩

/-- Euler constraints on simple cell types, allowing any genus-zero
trivalent polyhedral cell using only squares, pentagons and hexagons. -/
theorem charge {s p h v e : ℕ} (eu : v+(s+p+h) = e+2)
    (trivalent : 3*v = 2*e) (inc : 4*s+5*p+6*h = 2*e) :
    2*s+p = 12 ∧ e = 3*(s+p+h-2) ∧ v = 2*(s+p+h-2) := by omega

theorem cells {v e f : ℕ} (eu : v+f=e+2)
    (trivalent : 3*v=2*e) :
    (f = 14 → v = 24 ∧ e = 36) ∧ (f = 12 → v = 20 ∧ e = 30) := by omega

end Synergetics.Foams
