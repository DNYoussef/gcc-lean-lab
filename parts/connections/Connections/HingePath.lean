import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two rigid triangles sharing a fixed edge. Only the fourth point moves. -/
namespace Connections.HingePath
noncomputable section

local infixr:35 " AND " => And

abbrev Point := Prod Real (Prod Real Real)

def sq (a b : Point) : Real :=
  (a.1-b.1)^2 + (a.2.1-b.2.1)^2 + (a.2.2-b.2.2)^2

def A : Point := (0,0,0)
def B : Point := (2,0,0)
def C : Point := (1,1,0)
def top : Point := (1,0,1)
def bottom : Point := (1,0,-1)
def flat : Point := (1,-1,0)

def Fits (p : Point) : Prop := sq A p = 2 AND sq B p = 2

theorem placements : sq A B = 4 AND sq A C = 2 AND sq B C = 2 AND
    Fits top AND Fits bottom AND Fits flat AND sq C top = 2 AND sq C bottom = 2 AND
    sq C flat = 4 := by
  norm_num [Fits, sq, A, B, C, top, bottom, flat]

/-- Only two placements satisfy the bars in the plane of the fixed triangle. -/
theorem planar {p : Point} (h : Fits p) (z : p.2.2 = 0) : Or (p = C) (p = flat) := by
  cases p
  rename_i x yz
  cases yz
  rename_i y z'
  change z' = 0 at z
  subst z'
  have a := h.1
  have b := h.2
  simp only [sq, A, B] at a b
  have hx : x = 1 := by linarith
  subst x
  have hy : (y-1)*(y+1) = 0 := by linarith
  rcases mul_eq_zero.mp hy with h1 | h1
  focus
    left
    rw [show y = 1 by linarith]
    rfl
  focus
    right
    rw [show y = -1 by linarith]
    rfl

def Motion (p : Real -> Point) : Prop :=
  ContinuousOn p (Set.Icc 0 1) AND p 0 = top AND p 1 = bottom AND
  forall t : Real, Set.Icc 0 1 t -> Fits (p t) AND Not (p t = C)

theorem must_flat {p : Real -> Point} (h : Motion p) :
    Exists (fun t : Real => Set.Icc 0 1 t AND p t = flat) := by
  have hc := h.1
  have h0 := h.2.1
  have h1 := h.2.2.1
  have hp := h.2.2.2
  have hh : ContinuousOn (fun t => (p t).2.2) (Set.Icc 0 1) := hc.snd.snd
  have hz : Set.Icc (p 1).2.2 (p 0).2.2 0 := by
    rw [h1,h0]
    change (-1 : Real) <= 0 AND (0 : Real) <= 1
    norm_num
  have image := intermediate_value_Icc' zero_le_one hh hz
  cases image
  rename_i t ht0
  have ht := ht0.1
  have zt := ht0.2
  exact Exists.intro t (And.intro ht ((planar (hp t ht).1 zt).resolve_left (hp t ht).2))

theorem blocked : Not (Exists (fun p => Motion p AND forall t : Real, Set.Icc 0 1 t -> Not (p t = flat))) := by
  intro ex
  cases ex
  rename_i p hp
  cases must_flat hp.1
  rename_i t ht
  exact hp.2 t ht.1 ht.2

def arc (t : Real) : Point := (1, -Real.sqrt (4*t*(1-t)), 1-2*t)

theorem allowed : Motion arc := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  focus
    unfold arc
    fun_prop
  focus
    norm_num [arc, top]
  focus
    norm_num [arc, bottom]
  focus
    intro t ht
    have h := Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0:Real) <= 4)
      ht.1) (sub_nonneg.mpr ht.2))
    refine And.intro ?_ ?_
    focus
      constructor <;> simp only [sq, A, B, arc] <;> linarith
    focus
      intro bad
      have eq := congrArg (fun a : Point => a.2.1) bad
      change -Real.sqrt (4*t*(1-t)) = 1 at eq
      linarith [Real.sqrt_nonneg (4*t*(1-t))]

theorem halfway : arc (1/2) = flat := by
  norm_num [arc, flat]

/-- Changing just the sign of the second coordinate gives a failed route. -/
def arcPlus (t : Real) : Point := (1, Real.sqrt (4*t*(1-t)), 1-2*t)

theorem collision : arcPlus (1/2) = C := by
  norm_num [arcPlus, C]

theorem rejected : Not (Motion arcPlus) := by
  intro h
  have mid : Set.Icc (0 : Real) 1 (1/2) := And.intro (by norm_num) (by norm_num)
  exact (h.2.2.2 (1/2) mid).2 collision

end
end Connections.HingePath
