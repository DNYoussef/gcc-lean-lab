import Discovery.Uniform

/-! Existence and variational characterization of the resistance of a pair
and the resistance diameter. A path must use positive-conductance edges.
Loops and zero weights are permitted in the edge list. -/
noncomputable section
namespace Discovery.Entropy
open Finset Relation
variable {V E : Type*} [Fintype E] {a b : E → V} {w : E → ℝ}
    {i j : V} {C : ℝ}

def adjacent (a b : E → V) (w : E → ℝ) (i j : V) : Prop :=
  ∃ e, 0 < w e ∧ ((i=a e ∧ j=b e) ∨ (i=b e ∧ j=a e))

def Linked (a b : E → V) (w : E → ℝ) (i j : V) : Prop :=
  ReflTransGen (adjacent a b w) i j

def Connected (a b : E → V) (w : E → ℝ) : Prop :=
  ∀ i j, Linked a b w i j

private theorem direct (hw : ∀ e, 0 ≤ w e) (e : E) (he : 0 < w e) (f : V → ℝ) :
    (f (a e)-f (b e))^2 ≤ (w e)⁻¹ * energy a b w f := by
  rw [le_inv_mul_iff₀ he]
  exact single_le_sum (f := fun k => w k*(f (a k)-f (b k))^2)
    (fun k _ => mul_nonneg (hw k) (sq_nonneg _)) (mem_univ e)

theorem linked_bound (hw : ∀ e, 0 ≤ w e) (path : Linked a b w i j) :
    ∃ r : ℝ, 0 ≤ r ∧ PairControl a b w i j r := by
  induction path with
  | refl => exact ⟨0,le_rfl,fun _ => by simp⟩
  | @tail k l _ step ih =>
    obtain ⟨r,p,prev⟩ := ih
    obtain ⟨e,he,link⟩ := step
    refine ⟨2*(r+(w e)⁻¹),by positivity,fun f => ?_⟩
    have t : (f k - f l)^2 ≤ (w e)⁻¹ * energy a b w f := by
      rcases link with ⟨hk,hl⟩|⟨hk,hl⟩ <;> rw [hk,hl] <;> linarith only [direct (a := a) (b := b) hw e he f]
    linarith only [prev f,t,sq_nonneg (f i+f l-2*f k)]

/-- No positive-conductance path gives a 0/1 potential of zero energy. -/
theorem cut (hw : ∀ e, 0 ≤ w e) (hn : ¬Linked a b w i j) :
    ∃ f : V → ℝ, f i = 1 ∧ f j = 0 ∧ energy a b w f = 0 := by
  classical
  let f (k : V) : ℝ := if Linked a b w i k then 1 else 0
  refine ⟨f,if_pos (show Linked a b w i i from .refl),if_neg hn,?_⟩
  apply sum_eq_zero
  intro e _
  rcases (hw e).eq_or_lt with h|h
  · rw [← h,zero_mul]
  have eq : Linked a b w i (a e) ↔ Linked a b w i (b e) :=
    ⟨fun g => ReflTransGen.tail g ⟨e,h,.inl ⟨rfl,rfl⟩⟩,
     fun g => ReflTransGen.tail g ⟨e,h,.inr ⟨rfl,rfl⟩⟩⟩
  simp [f,eq]

theorem link_iff (hw : ∀ e, 0 ≤ w e) :
    Linked a b w i j ↔ ∃ r, 0 ≤ r ∧ PairControl a b w i j r := by
  refine ⟨linked_bound hw,?_⟩
  rintro ⟨r,_,ctrl⟩
  by_contra hn
  obtain ⟨f,x,y,z⟩ := cut hw hn
  have q := ctrl f
  rw [x,y,z] at q
  norm_num at q

/-- Test all pairs selected by S. Selecting the full relation gives the
resistance diameter. Selecting a singleton gives the pair resistance. -/
def ratios (a b : E → V) (w : E → ℝ) (S : V → V → Prop) : Set ℝ :=
  {r | ∃ (h : V → ℝ) (k l : V), S k l ∧ 0 < energy a b w h ∧
    r = (h k - h l)^2 / energy a b w h}

def resistance (a b : E → V) (w : E → ℝ) (i j : V) : ℝ :=
  sSup (ratios a b w (fun k l => k = i ∧ l = j))

def diameter (a b : E → V) (w : E → ℝ) : ℝ :=
  sSup (ratios a b w (fun _ _ => True))

/-- The supremum definitions are used only under boundedness, and an
explicit nonconstant test certifies that the supremum is positive. -/
private theorem sup_test {S : V → V → Prop}
    (hw : ∀ e, 0 ≤ w e) (hij : S i j) (ne : i ≠ j)
    (bd : ∃ r : ℝ, ∀ (f : V → ℝ) (k l : V), S k l →
        (f k - f l)^2 ≤ r * energy a b w f) :
    0 < sSup (ratios a b w S) ∧
    ∀ r : ℝ, (∀ (f : V → ℝ) k l, S k l → (f k-f l)^2 ≤ r*energy a b w f) ↔
        sSup (ratios a b w S) ≤ r := by
  classical
  obtain ⟨R,H⟩ := bd
  have upper (c : ℝ)
      (ctrl : ∀ (f : V → ℝ) k l, S k l → (f k-f l)^2 ≤ c*energy a b w f) :
      c ∈ upperBounds (ratios a b w S) := by
    rintro _ ⟨f,k,l,hkl,hp,rfl⟩
    exact (div_le_iff₀ hp).mpr (ctrl f k l hkl)
  have bounded : BddAbove (ratios a b w S) := ⟨R,upper R H⟩
  let f : V → ℝ := fun k => if k=i then 1 else 0
  have gap : 0 < (f i-f j)^2 := by simp [f,ne.symm]
  have pos : 0 < energy a b w f := by
    rcases (energy_nonneg a b hw f).eq_or_lt with z|t
    · have v := H f i j hij
      rw [← z,mul_zero] at v
      exact (not_lt.mpr v gap).elim
    exact t
  have mem : (f i-f j)^2 / energy a b w f ∈ ratios a b w S :=
    ⟨f,i,j,hij,pos,rfl⟩
  refine ⟨(div_pos gap pos).trans_le (le_csSup bounded mem),fun r => ?_⟩
  constructor
  · exact fun hh => csSup_le ⟨_,mem⟩ (upper r hh)
  · intro q g k l st
    rcases (energy_nonneg a b hw g).eq_or_lt with z|p
    · have v := H g k l st
      rw [← z,mul_zero] at v ⊢
      exact v
    exact (div_le_iff₀ p).mp ((le_csSup bounded
      (show (g k-g l)^2 / energy a b w g ∈ ratios a b w S from ⟨g,k,l,st,p,rfl⟩)).trans q)

theorem resistance_spec (hw : ∀ e, 0 ≤ w e) (path : Linked a b w i j) (ne : i ≠ j) :
    0 < resistance a b w i j ∧
    ∀ r, PairControl a b w i j r ↔ resistance a b w i j ≤ r := by
  obtain ⟨d,_,bd⟩ := linked_bound hw path
  have res := sup_test (a := a) (b := b) (S := fun k l => k=i ∧ l=j) hw ⟨rfl,rfl⟩ ne
    ⟨d,fun f k l m => by rw [m.1,m.2]; exact bd f⟩
  refine ⟨res.1,fun r => ?_⟩
  rw [resistance,← res.2]
  exact ⟨fun h f _ _ ⟨e,g⟩ => by rw [e,g]; exact h f,
    fun h f => h f i j ⟨rfl,rfl⟩⟩

theorem diameter_spec [Fintype V] [Nontrivial V] (hw : ∀ e, 0 ≤ w e)
    (conn : Connected a b w) :
    0 < diameter a b w ∧ ∀ r, Controls a b w r ↔ diameter a b w ≤ r := by
  classical
  obtain ⟨k,l,ne⟩ := exists_pair_ne V
  choose c h using fun t : V × V => linked_bound hw (conn t.1 t.2)
  obtain ⟨p,_,max⟩ := univ.exists_max_image c ⟨(k,l),mem_univ _⟩
  have bd (f : V → ℝ) (i j : V) : (f i-f j)^2 ≤ c p * energy a b w f :=
    ((h (i,j)).2 f).trans (mul_le_mul_of_nonneg_right (max (i,j) (mem_univ _))
      (energy_nonneg a b hw f))
  have res := sup_test (a := a) (b := b) (S := fun _ _ => True) hw trivial ne ⟨c p,fun f i j _ => bd f i j⟩
  refine ⟨res.1,fun r => ?_⟩
  rw [diameter,← res.2]
  exact ⟨fun ctrl f i j _ => ctrl f i j,fun h f i j => h f i j trivial⟩
end Discovery.Entropy
