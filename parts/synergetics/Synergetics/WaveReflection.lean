import Synergetics.DoubleRenewal

/-!
# Wave propagation across a Coxeter mirror

Smoothing by two stationary choices does not create any extra information:
equality of the ordinary walk history implies equality of the smoothed
value. It ensures strict comparisons can travel along every edge inside
a half-crystal, even at a site with a direct edge to its own mirror image.

Give a walk two ways to wait at each site. This is the zero-step
transform of [BostanEtAl2022], Lemmas 2.9 and 2.11. Subtract
the weighted count to a reflected target from the count to the
original target. On the chosen side, a neighbor on the mirror
contributes zero. An edge directly to the reflected site costs
one copy of the current difference. Two waits still leave one
copy to carry forward.

The reflection principle of [GesselZeilberger1992], Theorem 1,
requires that a path crossing a wall touch it. Here `Mirror`
allows a direct reflected edge. Take a start and target both in
the crystal on the chosen side. With a `Hub` at most twice the scale
away from each, `mirror_strict` propagates a positive difference
from the target through the hub to the start in four times the scale.
When two pairs share a start distinct from each target and the targets
have equal keys, `history_ne` uses a strict signal comparison at that
round to show that some two-deletion total differs by then.

References
[BostanEtAl2022] Alin Bostan, Jordan Tirrell, Bruce W. Westbury and Yi Zhang.
On some combinatorial sequences associated to invariant theory.
Preprint, version 2, 2022. arxiv:2110.13753

[GesselZeilberger1992] Ira M. Gessel and Doron Zeilberger.
Random walk in a Weyl chamber.
Proceedings of the American Mathematical Society 115, 27-31, 1992.
doi:10.1090/S0002-9939-1992-1092920-8
-/
set_option autoImplicit false

namespace Synergetics.Vacancy.Wave
open Synergetics.FCC
open Finset

/-- Start at a chosen walk length and iterate the sum of two waits and one length shift. -/
def heat (m : Nat) (q : FCC.Point) : Nat → Nat → FCC.Point → Nat
  | 0,i,p => (crystal m).hit q i p
  | t+1,i,p => 2*heat m q t i p + heat m q t (i+1) p

variable {m : Nat} {p q r : FCC.Point}

/-- Equal connecting counts through the offset plus the number of iterations give equal weighted counts.
-/
private theorem heat_eq {q' p' : FCC.Point} (t i : Nat)
    (h : ∀ j ≤ t+i, (crystal m).hit q j p = (crystal m).hit q' j p') :
    heat m q t i p = heat m q' t i p' := by
  induction t generalizing i with
  | zero => exact h i (by omega)
  | succ t ih =>
    rw [heat,heat,ih i (fun j hj => h j (by omega)),ih (i+1) (fun j hj => h j (by omega))]

/-- Raising the offset by one sums the weighted counts at adjacent starting sites. -/
private theorem heat_step (m t i : Nat) (q p : FCC.Point) :
    heat m q t (i+1) p = ∑ y ∈ (crystal m).adj p, heat m q t i y := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [heat,ih i,ih (i+1)]
    simp only [heat,sum_add_distrib,Finset.mul_sum]

/-- Root-to-endpoint walk count after adding two stationary choices. -/
def signal (m t : Nat) (p q : FCC.Point) := heat m q t 0 p

/-- Equal connecting histories through a given time give equal signals then. -/
theorem signal_eq {c d : FCC.Point} {t : Nat}
    (h : ∀ j ≤ t, (crystal m).hit q j p = (crystal m).hit d j c) :
    signal m t p q = signal m t c d := heat_eq t 0 h

/-- Take two copies at the current site and add one copy from each neighbor. -/
private theorem signal_step (m t : Nat) (p q : FCC.Point) :
    signal m (t+1) p q = 2*signal m t p q + ∑ x ∈ (crystal m).adj p, signal m t x q := by
  unfold signal
  rw [heat,heat_step m t 0]

/-- Pair symmetry, including endpoint exchange, preserves the signal. -/
theorem signal_invariant {c d : FCC.Point} (h : PairOrbit m p q c d)
    (hp : Inside m p) (hq : Inside m q) (t : Nat) :
    signal m t p q = signal m t c d := by
  apply signal_eq
  intro i _
  have hc : Inside m c ∧ Inside m d := by
    obtain ⟨f,g,hf,_,e⟩ := h
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(hf _ hp).1,(hf _ hq).1⟩
    · exact ⟨(hf _ hq).1,(hf _ hp).1⟩
  have u := h.hit hp hq i
  rw [(crystal m).hit_symm ((mem_crystal ..).mpr hp) ((mem_crystal ..).mpr hq),
      (crystal m).hit_symm ((mem_crystal ..).mpr hc.1) ((mem_crystal ..).mpr hc.2)] at u
  rw [(crystal m).hit_symm ((mem_crystal ..).mpr hp) ((mem_crystal ..).mpr hq),
      (crystal m).hit_symm ((mem_crystal ..).mpr hc.1) ((mem_crystal ..).mpr hc.2)]
  omega

/-- Require an involutive graph action moving the chosen side off itself, with edges staying on that
side, ending at a fixed point or going to the reflected site. -/
structure Mirror (m : Nat) (f : FCC.Point → FCC.Point) (P : FCC.Point → Prop) : Prop where
  invol : ∀ p, f (f p) = p
  action : IsAction m f f
  away : ∀ p, P p → ¬ P (f p)
  edge : ∀ p, P p → ∀ r ∈ (crystal m).adj p, P r ∨ f r = r ∨ r = f p

variable {f : FCC.Point → FCC.Point} {P : FCC.Point → Prop}

/-- Compare a target signal with the signal to its reflected image by integer subtraction. -/
def delta (m : Nat) (f : FCC.Point → FCC.Point) (q : FCC.Point) (t : Nat) (p : FCC.Point) : Int :=
  (signal m t p q : Int) - signal m t p (f q)

/-- The signed difference evolves by the same weighted adjacency rule. -/
private theorem delta_step (m : Nat) (f : FCC.Point → FCC.Point) (q : FCC.Point)
    (t : Nat) (p : FCC.Point) :
    delta m f q (t+1) p = 2*delta m f q t p + ∑ y ∈ (crystal m).adj p, delta m f q t y := by
  unfold delta
  rw [signal_step,signal_step,Finset.sum_sub_distrib]
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  omega

/-- Reflecting the starting point reverses the signal difference. -/
private theorem delta_antisymm (h : Mirror m f P) (hp : Inside m p) (hq : Inside m q) (t : Nat) :
    delta m f q t (f p) = -delta m f q t p := by
  have a : PairOrbit m p q (f p) (f q) := ⟨f,f,h.action,h.action,.inl ⟨rfl,rfl⟩⟩
  have b : PairOrbit m p (f q) (f p) q := ⟨f,f,h.action,h.action,.inl ⟨rfl,h.invol _⟩⟩
  unfold delta
  rw [← signal_invariant a hp hq,← signal_invariant b hp (h.action _ hq).1]
  omega

/-- Neighbors of a site in the crystal remain inside it. -/
private theorem inside_adj (hp : Inside m p) (hx : r ∈ (crystal m).adj p) : Inside m r :=
  (mem_crystal ..).mp ((crystal m).closed ((mem_crystal ..).mpr hp) hx)

/-- Each adjacency in the crystal can be traversed in reverse. -/
private theorem symm_adj (hp : Inside m p) (hx : r ∈ (crystal m).adj p) :
    p ∈ (crystal m).adj r :=
  ((crystal m).symm ((mem_crystal ..).mpr hp) ((mem_crystal ..).mpr (inside_adj hp hx))).mp hx

/-- If the difference is nonnegative on this side, the next value dominates the present one and each
same-side neighbor. -/
private theorem delta_lower (h : Mirror m f P) (hq : Inside m q) (hp : Inside m p) (pp : P p)
    (t : Nat) (ih : ∀ x, Inside m x → P x → 0 ≤ delta m f q t x) :
    0 ≤ delta m f q (t+1) p ∧ delta m f q t p ≤ delta m f q (t+1) p ∧
      ∀ y ∈ (crystal m).adj p, P y → delta m f q t y ≤ delta m f q (t+1) p := by
  -- Remove the only neighbor that could contribute a negative term.
  have good (x : FCC.Point) (hx : x ∈ ((crystal m).adj p).erase (f p)) :
      0 ≤ delta m f q t x := by
    obtain ⟨ne,in'⟩ := Finset.mem_erase.mp hx
    have loc := inside_adj hp in'
    rcases h.edge p pp x in' with pos|fix|bad
    · exact ih x loc pos
    · have sym := delta_antisymm h loc hq t
      rw [fix] at sym
      omega
    · exact (ne bad).elim
  have cur := ih p hp pp
  have nonneg := Finset.sum_nonneg good
  have step : delta m f q t p + (∑ x ∈ ((crystal m).adj p).erase (f p), delta m f q t x)
      ≤ delta m f q (t+1) p := by
    rw [delta_step]
    -- A reflected neighbor cancels one of the two copies at the current site.
    by_cases e : f p ∈ (crystal m).adj p
    · rw [← Finset.sum_erase_add _ _ e,delta_antisymm h hp hq]
      omega
    · rw [Finset.erase_eq_of_notMem e]
      omega
  refine ⟨by omega, by omega, ?_⟩
  intro y hy py
  by_cases e : y = f p
  · subst y
    rw [delta_antisymm h hp hq]
    omega
  have d := Finset.single_le_sum good (Finset.mem_erase.mpr ⟨e,hy⟩)
  omega

/-- For a target on this side the original signal is never less than the reflected signal here. -/
private theorem delta_nonneg (h : Mirror m f P) (hq : Inside m q) (pq : P q) (t : Nat) :
    ∀ x, Inside m x → P x → 0 ≤ delta m f q t x := by
  induction t with
  | zero =>
    intro x _ px
    by_cases e : x = f q
    · exact (h.away q pq (e ▸ px)).elim
    simp [delta,signal,heat,Graph.hit,e]
    split <;> omega
  | succ t ih =>
    intro x hx px
    exact (delta_lower h hq hx px t ih).1


/-- Every site on this side can descend to the hub in at most 2m steps.
The center is allowed to stay in place. -/
structure Hub (m : Nat) (P : FCC.Point → Prop) (c : FCC.Point)
    (within : Nat → FCC.Point → Prop) : Prop where
  covers : ∀ p, Inside m p → P p → within (2*m) p
  base : ∀ p, within 0 p → p = c
  step : ∀ n p, Inside m p → P p → within (n+1) p →
    p = c ∨ ∃ y ∈ (crystal m).adj p, P y ∧ within n y

variable {c : FCC.Point} {dist : Nat → FCC.Point → Prop}

/-- The difference can propagate to the hub or back within the specified step budget. -/
private theorem route (h : Mirror m f P) (hc : Hub m P c dist)
    (hq : Inside m q) (pq : P q) (n : Nat) (hp : Inside m p) (pp : P p) (reach : dist n p)
    (t : Nat) :
    delta m f q t p ≤ delta m f q (t+n) c ∧ delta m f q t c ≤ delta m f q (t+n) p := by
  have step (j : Nat) (y : FCC.Point) (hy : Inside m y) (py : P y) :=
    (delta_lower h hq hy py j (delta_nonneg h hq pq j)).2
  -- Induct on the budget, allowing the hub to wait for unused steps.
  induction n generalizing t p with
  | zero =>
    rw [hc.base p reach, Nat.add_zero]
    exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rcases hc.step n p hp pp reach with e|⟨y,hy,py,ny⟩
    · rw [← e]
      have asc (k : Nat) : delta m f q t p ≤ delta m f q (t+k) p := by
        induction k with
        | zero => exact le_rfl
        | succ k next => exact next.trans (step (t+k) p hp pp).1
      exact ⟨asc _,asc _⟩
    · have gy := inside_adj hp hy
      constructor
      · have a := (step t y gy py).2 _ (symm_adj hp hy) pp
        rw [show t + (n+1) = (t+1)+n by omega]
        exact a.trans (ih gy py ny (t+1)).1
      · exact (ih gy py ny t).2.trans ((step (t+n) p hp pp).2 _ hy py)

/-- Strict ordering after adding two loops per site. The original
unweighted histories then cannot agree through round 4m. -/
theorem mirror_strict (h : Mirror m f P) (hc : Hub m P c dist)
    (hp : Inside m p) (pp : P p) (hq : Inside m q) (pq : P q) :
    signal m (4*m) p (f q) < signal m (4*m) p q := by
  have ne : q ≠ f q := fun e => h.away q pq (e ▸ pq)
  have base : 0 < delta m f q 0 q := by simp [delta,signal,heat,Graph.hit,ne]
  -- Route the initial positive value from the target to the hub and then to the starting site.
  have a := (route h hc hq pq (2*m) hq pq (hc.covers q hq pq) 0).1
  have b := (route h hc hq pq (2*m) hp pp (hc.covers p hp pp) (0+2*m)).2
  have r := base.trans_le (a.trans b)
  rw [show 0+2*m+2*m=4*m by omega,delta] at r
  omega

/-- Comparison of two-deletion histories via the heat value. -/
theorem history_ne (hp : Inside m p) (hq : Inside m q) (hr : Inside m r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : key q = key r)
    (lt : signal m (4*m) p r < signal m (4*m) p q) :
    ∃ i ≤ 4*m, deletedPair m p q i ≠ deletedPair m p r i := by
  by_contra! no
  exact (Nat.ne_of_lt lt) (signal_eq ((pair_history_iff_hit hp hq hp hr hpq hpr rfl hqr _).mp no)).symm

end Synergetics.Vacancy.Wave
