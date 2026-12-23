import Discovery.Uniform

/-! Existence and variational characterization of the resistance of a pair
and the resistance diameter. A path must use positive-conductance edges.
Loops and zero weights are permitted in the edge list.

What is proved, in plain words. A network has finitely many edges e from a e to b e with conductance
w e >= 0, and E(h) = sum_e w e (h (a e) - h (b e))^2 is the energy of a potential h.
* `Linked i j` means a path of positive-conductance edges joins i and j. `link_iff`: i and j are
  linked exactly when some finite constant r satisfies (h i - h j)^2 <= r E(h) for every h
  (`PairControl`).
* `resistance i j` is the supremum of (h i - h j)^2 / E(h) over potentials with E(h) > 0, and
  `diameter` is the same supremum over all pairs. `resistance_spec`: for linked i != j, the
  resistance is positive and a constant r controls the pair exactly when resistance <= r.
  `diameter_spec`: the same for all pairs of a connected network on a finite vertex type with at
  least two distinct vertices.

Idea of the argument. A path gives a finite constant by induction on its length: one edge e
satisfies (h a - h b)^2 <= E(h)/w e, and two steps combine by (x + y)^2 <= 2 x^2 + 2 y^2. With no
path, the indicator of the set reachable from i has energy 0 and separates i from j. The generic
lemma `sup_test` turns "has a finite control constant" into "the supremum is a least control
constant", using the indicator of i as a test potential to show the supremum is positive.

Comparison with the literature. [DoyleSnell2000], Section 1.3.5, state in Exercise 1.3.11 (p. 50 of
the arXiv text) the Dirichlet principle: among potentials with value 1 at a and 0 at b, the energy
(half the sum over ordered pairs of (u_x - u_y)^2 C_xy; to match the energy used here, set C_xy to
the total conductance of all listed edges joining x and y in either orientation and use it in both
matrix entries, so that the factor 1/2 counts each listed edge once) is minimized by the voltages of
the electric network, and nearby they identify the energy of the unit current flow with the
effective resistance. With the electrical normalization the minimum is 1/R, where R is the effective
resistance; rescaling a potential by its endpoint drop gives the reciprocal supremum formula. Lean
takes that supremum as the DEFINITION of `resistance`: the Lean files do not prove that it equals
the electrical resistance. For the optimal oscillation constant and resistance diameter see
Lenz, Schmidt and Stollmann, Prop. 3.4, https://arxiv.org/pdf/1801.09279v2#page=12.
Here a path bound and a test potential give the least control constant. The textbook proof of the
Dirichlet principle was not compared, and the induction along a path with the loss factor 2 is not
claimed sharp. Lean assigns 0 to the supremum of an empty set of reals or one unbounded above. The
specification theorems give conditions under which the quotient set is nonempty and bounded and its
supremum is the positive least control constant.

References
[DoyleSnell2000] P. G. Doyle, J. L. Snell, "Random walks and electric networks", arXiv:math/0001057
  (version 3.02, 2000). -/
noncomputable section
namespace Discovery.Entropy
open Finset Relation
variable {V E : Type*} [Fintype E] {a b : E → V} {w : E → ℝ}
    {i j : V} {C : ℝ}

/-- Vertices i and j are adjacent when some edge with positive conductance joins them, in either
direction. -/
def adjacent (a b : E → V) (w : E → ℝ) (i j : V) : Prop :=
  ∃ e, 0 < w e ∧ ((i=a e ∧ j=b e) ∨ (i=b e ∧ j=a e))

/-- i and j are linked: there is a finite path of adjacent steps from i to j (the reflexive-transitive
closure of `adjacent`). -/
def Linked (a b : E → V) (w : E → ℝ) (i j : V) : Prop :=
  ReflTransGen (adjacent a b w) i j

/-- Every two vertices are linked. -/
def Connected (a b : E → V) (w : E → ℝ) : Prop :=
  ∀ i j, Linked a b w i j

omit [Fintype E] in
/-- Crossing a positive edge leaves the reachable component unchanged. -/
theorem linked_edge (a b : E -> V) (w : E -> Real) (i : V) {e : E} (h : 0 < w e) :
    Linked a b w i (a e) <-> Linked a b w i (b e) :=
  Iff.intro
    (fun g => ReflTransGen.tail g (Exists.intro e
      (And.intro h (Or.inl (And.intro rfl rfl)))))
    (fun g => ReflTransGen.tail g (Exists.intro e
      (And.intro h (Or.inr (And.intro rfl rfl)))))

/-- When all conductances are nonnegative, each edge term is at most the total energy. For an edge with
w e > 0, divide by w e to get (f (a e) - f (b e))^2 <= E(f)/w e. -/
private theorem direct (hw : ∀ e, 0 ≤ w e) (e : E) (he : 0 < w e) (f : V → ℝ) :
    (f (a e)-f (b e))^2 ≤ (w e)⁻¹ * energy a b w f := by
  -- Clear the positive factor w e: the claim becomes w e (f (a e) - f (b e))^2 <= E(f).
  rw [le_inv_mul_iff₀ he]
  -- One term of a sum of nonnegative terms is at most the sum.
  exact single_le_sum (f := fun k => w k*(f (a k)-f (b k))^2)
    (fun k _ => mul_nonneg (hw k) (sq_nonneg _)) (mem_univ e)

/-- Hypotheses: w >= 0 and i, j are linked. Conclusion: some r >= 0 satisfies (f i - f j)^2 <= r E(f)
for every potential f. This construction gives a finite bound: appending an edge e replaces r by 2 (r +
1/w e). -/
theorem linked_bound (hw : ∀ e, 0 ≤ w e) (path : Linked a b w i j) :
    ∃ r : ℝ, 0 ≤ r ∧ PairControl a b w i j r := by
  -- Induct on the path. Zero steps: r = 0, since f i - f i = 0. Last step: a positive edge from k
  -- to l extends a path from i to k that already has constant r (ih).
  induction path with
  | refl => exact ⟨0,le_rfl,fun _ => by simp⟩
  | @tail k l _ step ih =>
    obtain ⟨r,p,prev⟩ := ih
    obtain ⟨e,he,link⟩ := step
    -- The new constant is 2 (r + 1/w e). The previous constant r is nonnegative by the induction
    -- hypothesis, and 1/w e is positive.
    refine ⟨2*(r+(w e)⁻¹),by positivity,fun f => ?_⟩
    -- The last edge alone: (f k - f l)^2 <= E(f)/w e, from `direct`, whichever way the edge points.
    have t : (f k - f l)^2 ≤ (w e)⁻¹ * energy a b w f := by
      rcases link with ⟨hk,hl⟩|⟨hk,hl⟩ <;> rw [hk,hl] <;> linarith only [direct (a := a) (b := b) hw e he f]
    -- With x = f i - f k and y = f k - f l, (x + y)^2 <= 2 x^2 + 2 y^2, because 2 x^2 + 2 y^2 - (x
    -- + y)^2 = (x - y)^2 = (f i + f l - 2 f k)^2 >= 0. Together with ih and t this gives the new
    -- constant.
    linarith only [prev f,t,sq_nonneg (f i+f l-2*f k)]

/-- Assume all conductances are nonnegative. If no positive-conductance path joins i to j, the indicator
of the vertices reachable from i has f i = 1, f j = 0 and zero energy: every edge of positive
conductance has both ends inside or both outside that set. -/
theorem cut (hw : ∀ e, 0 ≤ w e) (hn : ¬Linked a b w i j) :
    ∃ f : V → ℝ, f i = 1 ∧ f j = 0 ∧ energy a b w f = 0 := by
  classical
  let f (k : V) : ℝ := if Linked a b w i k then 1 else 0
  refine ⟨f,if_pos (show Linked a b w i i from .refl),if_neg hn,?_⟩
  apply sum_eq_zero
  intro e _
  -- Show every edge term of the energy is 0. If w e = 0 the term vanishes. If w e > 0, a path to
  -- either end of e extends across e to the other end (`eq`), so f takes equal values at both ends
  -- and the term vanishes as well.
  rcases (hw e).eq_or_lt with h|h
  · rw [← h,zero_mul]
  have eq := linked_edge a b w i h
  simp [f,eq]

/-- Hypothesis: w >= 0. Conclusion: i and j are linked exactly when some r >= 0 has (h i - h j)^2 <= r
E(h) for every potential h. Finite control is a purely combinatorial property, the existence of a
positive-conductance path. -/
theorem link_iff (hw : ∀ e, 0 ≤ w e) :
    Linked a b w i j ↔ ∃ r, 0 ≤ r ∧ PairControl a b w i j r := by
  refine ⟨linked_bound hw,?_⟩
  rintro ⟨r,_,ctrl⟩
  -- Converse: if i and j are not linked, `cut` gives a potential with f i - f j = 1 and energy 0,
  -- which would force 1 <= r * 0, a contradiction.
  by_contra hn
  obtain ⟨f,x,y,z⟩ := cut hw hn
  have q := ctrl f
  rw [x,y,z] at q
  norm_num at q

/-- The set of quotients (h k - h l)^2 / E(h) for potentials h with E(h) > 0 and pairs (k, l) with S k
l. Taking its supremum gives the diameter when S selects all pairs, and the pair resistance when S
selects just (i, j). -/
def ratios (a b : E → V) (w : E → ℝ) (S : V → V → Prop) : Set ℝ :=
  {r | ∃ (h : V → ℝ) (k l : V), S k l ∧ 0 < energy a b w h ∧
    r = (h k - h l)^2 / energy a b w h}

/-- The pair resistance, defined as the supremum of (h i - h j)^2 / E(h) over potentials with E(h) > 0.
Lean assigns 0 to the supremum of an empty set of reals or one unbounded above. `resistance_spec` gives conditions
under which the quotient set is nonempty and bounded and the supremum is the positive least control
constant. -/
def resistance (a b : E → V) (w : E → ℝ) (i j : V) : ℝ :=
  sSup (ratios a b w (fun k l => k = i ∧ l = j))

/-- The resistance diameter: the same supremum, over all pairs of vertices. -/
def diameter (a b : E → V) (w : E → ℝ) : ℝ :=
  sSup (ratios a b w (fun _ _ => True))

/-- The supremum definitions are used only under boundedness, and an explicit nonconstant test certifies
that the supremum is positive. Generic least-constant lemma. Hypotheses: w >= 0, the pair relation S
contains (i, j) with i != j, and some finite r controls all pairs of S. Conclusion: the supremum of the
quotients is positive, and a constant r controls all pairs of S exactly when the supremum is <= r. -/
private theorem sup_test {S : V → V → Prop}
    (hw : ∀ e, 0 ≤ w e) (hij : S i j) (ne : i ≠ j)
    (bd : ∃ r : ℝ, ∀ (f : V → ℝ) (k l : V), S k l →
        (f k - f l)^2 ≤ r * energy a b w f) :
    0 < sSup (ratios a b w S) ∧
    ∀ r : ℝ, (∀ (f : V → ℝ) k l, S k l → (f k-f l)^2 ≤ r*energy a b w f) ↔
        sSup (ratios a b w S) ≤ r := by
  classical
  obtain ⟨R,H⟩ := bd
  -- Any valid constant c is an upper bound of the quotients: divide the control inequality by the
  -- positive energy.
  have upper (c : ℝ)
      (ctrl : ∀ (f : V → ℝ) k l, S k l → (f k-f l)^2 ≤ c*energy a b w f) :
      c ∈ upperBounds (ratios a b w S) := by
    rintro _ ⟨f,k,l,hkl,hp,rfl⟩
    exact (div_le_iff₀ hp).mpr (ctrl f k l hkl)
  -- The given R bounds the quotients above. The indicator test below supplies a member of the
  -- quotient set, so its supremum has the usual least-upper-bound property.
  have bounded : BddAbove (ratios a b w S) := ⟨R,upper R H⟩
  -- Test potential: the indicator of i. Then (f i - f j)^2 = 1, since i != j.
  let f : V → ℝ := fun k => if k=i then 1 else 0
  have gap : 0 < (f i-f j)^2 := by simp [f,ne.symm]
  -- Its energy is positive: if it were 0, the control inequality for (i, j) would read 1 <= R * 0.
  have pos : 0 < energy a b w f := by
    rcases (energy_nonneg a b hw f).eq_or_lt with z|t
    · have v := H f i j hij
      rw [← z,mul_zero] at v
      exact (not_lt.mpr v gap).elim
    exact t
  -- So 1/E(f) is one of the quotients, and the supremum is at least that positive number.
  have mem : (f i-f j)^2 / energy a b w f ∈ ratios a b w S :=
    ⟨f,i,j,hij,pos,rfl⟩
  refine ⟨(div_pos gap pos).trans_le (le_csSup bounded mem),fun r => ?_⟩
  -- (->) A valid constant c is an upper bound of all quotients, so sSup <= c. (<-) If sSup <= r,
  -- then each quotient is <= sSup <= r, which rearranges to the control inequality when the energy
  -- is positive. A potential with zero energy is handled by the finite bound itself: it forces (g k
  -- - g l)^2 <= 0.
  constructor
  · exact fun hh => csSup_le ⟨_,mem⟩ (upper r hh)
  · intro q g k l st
    rcases (energy_nonneg a b hw g).eq_or_lt with z|p
    · have v := H g k l st
      rw [← z,mul_zero] at v ⊢
      exact v
    exact (div_le_iff₀ p).mp ((le_csSup bounded
      (show (g k-g l)^2 / energy a b w g ∈ ratios a b w S from ⟨g,k,l,st,p,rfl⟩)).trans q)

/-- Hypotheses: w >= 0, i and j linked, i != j. Conclusion: the resistance is positive and a constant r
satisfies PairControl exactly when resistance <= r. So the resistance is the least constant controlling
the pair. -/
theorem resistance_spec (hw : ∀ e, 0 ≤ w e) (path : Linked a b w i j) (ne : i ≠ j) :
    0 < resistance a b w i j ∧
    ∀ r, PairControl a b w i j r ↔ resistance a b w i j ≤ r := by
  -- A path gives a finite control constant d, so the quotients of the single pair are bounded.
  obtain ⟨d,_,bd⟩ := linked_bound hw path
  have res := sup_test (a := a) (b := b) (S := fun k l => k=i ∧ l=j) hw ⟨rfl,rfl⟩ ne
    ⟨d,fun f k l m => by rw [m.1,m.2]; exact bd f⟩
  refine ⟨res.1,fun r => ?_⟩
  -- Unfold `resistance` and use the iff from sup_test, in which the relation S selects the single
  -- pair (i, j).
  rw [resistance,← res.2]
  exact ⟨fun h f _ _ ⟨e,g⟩ => by rw [e,g]; exact h f,
    fun h f => h f i j ⟨rfl,rfl⟩⟩

/-- Hypotheses: w >= 0, a finite vertex type with at least two points, and the network connected.
Conclusion: the diameter is positive and a constant r satisfies Controls (every pair controlled by r)
exactly when diameter <= r. So the diameter is the least constant controlling all pairs at once. -/
theorem diameter_spec [Fintype V] [Nontrivial V] (hw : ∀ e, 0 ≤ w e)
    (conn : Connected a b w) :
    0 < diameter a b w ∧ ∀ r, Controls a b w r ↔ diameter a b w ≤ r := by
  classical
  obtain ⟨k,l,ne⟩ := exists_pair_ne V
  -- For each ordered pair choose a finite control constant from its connecting path, then take the
  -- largest over the finite set of pairs.
  choose c h using fun t : V × V => linked_bound hw (conn t.1 t.2)
  obtain ⟨p,_,max⟩ := univ.exists_max_image c ⟨(k,l),mem_univ _⟩
  -- Then a single constant, the largest, controls every pair.
  have bd (f : V → ℝ) (i j : V) : (f i-f j)^2 ≤ c p * energy a b w f :=
    ((h (i,j)).2 f).trans (mul_le_mul_of_nonneg_right (max (i,j) (mem_univ _))
      (energy_nonneg a b hw f))
  -- Apply sup_test with S the full relation (all pairs).
  have res := sup_test (a := a) (b := b) (S := fun _ _ => True) hw trivial ne ⟨c p,fun f i j _ => bd f i j⟩
  refine ⟨res.1,fun r => ?_⟩
  rw [diameter,← res.2]
  exact ⟨fun ctrl f i j _ => ctrl f i j,fun h f i j => h f i j trivial⟩
end Discovery.Entropy
