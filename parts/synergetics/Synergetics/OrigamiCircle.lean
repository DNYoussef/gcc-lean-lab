import Synergetics.Origami
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# A flat quarter-disc packet

Claim ids (ledger/status.tsv): syn1_08-C45. The three diameters are x = y, x = 0 and y = 0.
The diagonal splits only two opposite quadrants. The resulting six panels
have angles 45, 45, 90, 45, 45, 90 degrees in circular order. We model
ideal zero-thickness folding without specifying a stacking order.
-/

set_option autoImplicit false
namespace Synergetics.Origami.Circle
noncomputable section

def diagonal : Crease := ⟨-1,1,0,by norm_num⟩
def vertical : Crease := ⟨-1,0,0,by norm_num⟩
def horizontal : Crease := ⟨0,-1,0,by norm_num⟩

def packet (p : XY) : XY := (|max p.1 p.2|,|min p.1 p.2|)

theorem three_folds (p : XY) :
    horizontal.fold (vertical.fold (diagonal.fold p)) = packet p := by
  have h (x y : ℝ) : horizontal.fold (x,y) = (x,|y|) := by
    simp only [Crease.fold,Crease.level,horizontal]
    split
    · rw [abs_of_nonneg (by linarith)]
    · rw [abs_of_nonpos (by linarith)]
      simp only [Crease.mirror,horizontal,Crease.level,Prod.mk.injEq]
      constructor <;> ring
  have v (x y : ℝ) : vertical.fold (x,y) = (|x|,y) := by
    simp only [Crease.fold,Crease.level,vertical]
    split
    · rw [abs_of_nonneg (by linarith)]
    · rw [abs_of_nonpos (by linarith)]
      simp only [Crease.mirror,vertical,Crease.level,Prod.mk.injEq]
      constructor <;> ring
  have d : diagonal.fold p = (max p.1 p.2,min p.1 p.2) := by
    simp only [Crease.fold,Crease.level,diagonal]
    split
    · rw [max_eq_left (by linarith : p.2 ≤ p.1),min_eq_right (by linarith : p.2 ≤ p.1)]
    · rw [max_eq_right (by linarith : p.1 ≤ p.2),min_eq_left (by linarith : p.1 ≤ p.2)]
      simp only [Crease.mirror,diagonal,Crease.level,Prod.mk.injEq]
      constructor <;> ring
  rw [d,v,h,packet]

theorem packet_continuous : Continuous packet :=
  (continuous_fst.max continuous_snd).abs.prodMk (continuous_fst.min continuous_snd).abs

/-- Closed sectors, counterclockwise from the positive x-axis. -/
def sector : Fin 6 → XY → Prop
  | 0, p => 0 ≤ p.2 ∧ p.2 ≤ p.1
  | 1, p => 0 ≤ p.1 ∧ p.1 ≤ p.2
  | 2, p => p.1 ≤ 0 ∧ 0 ≤ p.2
  | 3, p => p.1 ≤ p.2 ∧ p.2 ≤ 0
  | 4, p => p.2 ≤ p.1 ∧ p.1 ≤ 0
  | 5, p => p.2 ≤ 0 ∧ 0 ≤ p.1

theorem sectors_cover (p : XY) : ∃ i, sector i p := by
  rcases le_total 0 p.1 with hx|hx <;> rcases le_total 0 p.2 with hy|hy
  · rcases le_total p.1 p.2 with h|h
    · exact ⟨1,hx,h⟩
    · exact ⟨0,hy,h⟩
  · exact ⟨5,hy,hx⟩
  · exact ⟨2,hx,hy⟩
  · rcases le_total p.1 p.2 with h|h
    · exact ⟨3,h,hy⟩
    · exact ⟨4,h,hx⟩

private def flatten : Fin 6 → XY → XY
  | 0, p => p
  | 1, p => (p.2,p.1)
  | 2, p => (p.2,-p.1)
  | 3, p => (-p.2,-p.1)
  | 4, p => (-p.1,-p.2)
  | 5, p => (p.1,-p.2)

private theorem panel_map (i : Fin 6) (p : XY) (h : sector i p) : packet p = flatten i p := by
  fin_cases i <;> change _ ∧ _ at h <;> obtain ⟨a,b⟩ := h
  · rw [packet,max_eq_left b,min_eq_right b,abs_of_nonneg a,abs_of_nonneg (a.trans b)]
    rfl
  · rw [packet,max_eq_right b,min_eq_left b,abs_of_nonneg a,abs_of_nonneg (a.trans b)]
    rfl
  · rw [packet,max_eq_right (a.trans b),min_eq_left (a.trans b),
      abs_of_nonpos a,abs_of_nonneg b]
    rfl
  · rw [packet,max_eq_right a,min_eq_left a,abs_of_nonpos b,abs_of_nonpos (a.trans b)]
    rfl
  · rw [packet,max_eq_left a,min_eq_right a,abs_of_nonpos b,abs_of_nonpos (a.trans b)]
    rfl
  · rw [packet,max_eq_left (a.trans b),min_eq_right (a.trans b),
      abs_of_nonpos a,abs_of_nonneg b]
    rfl

theorem sector_isometry (i : Fin 6) {p q : XY} (hp : sector i p) (hq : sector i q) :
    sq (packet p) (packet q) = sq p q := by
  rw [panel_map i p hp,panel_map i q hq]
  fin_cases i <;> simp [flatten,sq] <;> ring

def disc (r : ℝ) := {p : XY | p.1^2+p.2^2 ≤ r^2}
def quarter (r : ℝ) := {p : XY | p ∈ disc r ∧ 0 ≤ p.1 ∧ 0 ≤ p.2}

theorem radius_preserved (p : XY) :
    (packet p).1^2+(packet p).2^2 = p.1^2+p.2^2 := by
  simp only [packet,sq_abs]
  rcases le_total p.1 p.2 with e|e
  · rw [max_eq_right e,min_eq_left e,add_comm]
  · rw [max_eq_left e,min_eq_right e]

theorem packet_preimage_disc (r : ℝ) (p : XY) : packet p ∈ disc r ↔ p ∈ disc r := by
  simp only [disc,Set.mem_setOf_eq,radius_preserved]

theorem packet_image (r : ℝ) : packet '' disc r = quarter r := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(packet_preimage_disc r q).mpr hq,abs_nonneg _,abs_nonneg _⟩
  · rintro ⟨hp,hx,hy⟩
    have h : -p.2 ≤ p.1 := by linarith
    have e : packet (p.1,-p.2) = p := by
      simp only [packet,max_eq_left h,min_eq_right h,abs_neg,abs_of_nonneg hx,
        abs_of_nonneg hy]
    refine ⟨_,(packet_preimage_disc r _).mp ?_,e⟩
    rwa [e]

/-- Away from the axes and diagonal, every folded point has four sheets. -/
theorem four_layers (r x y : ℝ) (inDisc : (x,y) ∈ disc r)
    (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    {p ∈ disc r | packet p = (x,y)}.ncard = 4 := by
  have same : {p ∈ disc r | packet p = (x,y)} = {p | packet p = (x,y)} := by
    ext p
    simp only [Set.mem_setOf_eq,and_iff_right_iff_imp]
    intro e
    rw [← packet_preimage_disc,e]
    exact inDisc
  rw [same]
  rcases lt_or_gt_of_ne hne with h|h
  · have eq : {p | packet p = (x,y)} = {(-x,-y),(-y,-x),(-y,x),(x,-y)} := by
      ext ⟨a,b⟩
      simp only [Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff,packet,Prod.mk.injEq,
        abs_eq hx.le,abs_eq hy.le]
      rcases le_total a b with ab|ab
      · rw [max_eq_right ab,min_eq_left ab]
        constructor
        · rintro ⟨e|e,f|f⟩ <;> simp [e,f] <;> linarith
        · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> first | (simp; done) | linarith
      · rw [max_eq_left ab,min_eq_right ab]
        constructor
        · rintro ⟨e|e,f|f⟩ <;> simp [e,f] <;> linarith
        · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> first | (simp; done) | linarith
    rw [eq,Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,
      Set.ncard_insert_of_notMem,Set.ncard_singleton]
    all_goals simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    · rintro ⟨_,_⟩; linarith
    · rintro (⟨_,_⟩|⟨_,_⟩) <;> linarith
    · rintro (⟨_,_⟩|⟨_,_⟩|⟨_,_⟩) <;> linarith
  · have eq : {p | packet p = (x,y)} = {(x,y),(y,x),(-y,x),(x,-y)} := by
      ext ⟨a,b⟩
      simp only [Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff,packet,Prod.mk.injEq,
        abs_eq hx.le,abs_eq hy.le]
      rcases le_total a b with ab|ab
      · rw [max_eq_right ab,min_eq_left ab]
        constructor
        · rintro ⟨e|e,f|f⟩ <;> simp [e,f] <;> linarith
        · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> first | (simp; done) | linarith
      · rw [max_eq_left ab,min_eq_right ab]
        constructor
        · rintro ⟨e|e,f|f⟩ <;> simp [e,f] <;> linarith
        · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> first | (simp; done) | linarith
    rw [eq,Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,
      Set.ncard_insert_of_notMem,Set.ncard_singleton]
    all_goals simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    · rintro ⟨_,_⟩; linarith
    · rintro (⟨_,_⟩|⟨_,_⟩) <;> linarith
    · rintro (⟨_,_⟩|⟨_,_⟩|⟨_,_⟩) <;> linarith

end
end Synergetics.Origami.Circle
