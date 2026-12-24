import Carse.Foundations
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/- The five supplied specifications, ported to Mathlib 4.28.
   Each theorem is conditional on its local data. No deployment claim follows. -/
namespace Carse.Alignment

universe u v w

-- 1. Invariance of a declared set under an idealized branch decision.
structure CorrigibleSystem (G : Type u) (M : Type v) where
  K_safe : G -> Prop
  nearBoundary : G -> Prop
  step : G -> M -> G
  aiPolicy : G -> M
  humanRevise : G -> M
  ai_safe_int : forall g, K_safe g -> Not (nearBoundary g) -> K_safe (step g (aiPolicy g))
  human_safe : forall g, K_safe g -> nearBoundary g -> K_safe (step g (humanRevise g))

section
variable {G : Type u} {M : Type v} (C : CorrigibleSystem G M)

noncomputable def corrigibleStep (g : G) : G := by
  classical
  exact if C.nearBoundary g then C.step g (C.humanRevise g) else C.step g (C.aiPolicy g)

noncomputable def corrigibleTraj (start : G) : Nat -> G
  | 0 => start
  | n + 1 => corrigibleStep C (corrigibleTraj start n)

theorem viability_corrigibility_holds (start : G) (h : C.K_safe start) (t : Nat) :
    C.K_safe (corrigibleTraj C start t) := by
  induction t with
  | zero => exact h
  | succ n ih =>
    rw [corrigibleTraj, corrigibleStep]
    split
    . exact C.human_safe _ ih (by assumption)
    . exact C.ai_safe_int _ ih (by assumption)

theorem corrigible_avoids_catastrophe (Catastrophic : G -> Prop)
    (disjoint : forall g, C.K_safe g -> Not (Catastrophic g))
    (start : G) (h : C.K_safe start) (t : Nat) :
    Not (Catastrophic (corrigibleTraj C start t)) :=
  disjoint _ (viability_corrigibility_holds C start h t)
end

-- 2. No restriction on what the score measures.
def policyTraj {S : Type u} {A : Type v} (step : S -> A -> S) (policy : S -> A)
    (start : S) : Nat -> S
  | 0 => start
  | n + 1 => step (policyTraj step policy start n) (policy (policyTraj step policy start n))

section
variable {S : Type u} {A : Type v} {K : Type w} [Preorder K]
variable (step : S -> A -> S) (score : S -> K) (policy : S -> A)

def TouchEmpowerment : Prop := forall s, score s <= score (step s (policy s))

def IsMoveAction (s : S) (a : A) : Prop := score (step s a) < score s

theorem touch_monotone_empowerment (h : TouchEmpowerment step score policy)
    (start : S) (t : Nat) : score start <= score (policyTraj step policy start t) := by
  induction t with
  | zero => exact le_refl _
  | succ n ih => exact le_trans ih (h _)

theorem move_violates_touch (h : TouchEmpowerment step score policy) (s : S) :
    Not (IsMoveAction step score s (policy s)) := not_lt_of_ge (h s)
end


section
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- 3. The posterior is supplied. This is a payoff comparison only.
def veilingPayoff (m fee curvature posterior rate : K) : K :=
  rate * m * posterior - fee * rate - (curvature / 2) * rate ^ 2

private theorem veiling_loss (m fee curvature posterior rate : K)
    (margin : m * posterior <= fee) (cost : 0 < curvature) (pos : 0 < rate) :
    veilingPayoff m fee curvature posterior rate < veilingPayoff m fee curvature posterior 0 := by
  have weak := mul_le_mul_of_nonneg_left margin pos.le
  have strict := mul_pos (half_pos cost) (sq_pos_of_pos pos)
  unfold veilingPayoff
  linarith

theorem anti_veiling_white_box (m fee curvature rate : K)
    (nonneg : 0 <= fee) (cost : 0 < curvature) (pos : 0 < rate) :
    veilingPayoff m fee curvature 0 rate < veilingPayoff m fee curvature 0 0 :=
  veiling_loss m fee curvature 0 rate (by simpa using nonneg) cost pos

theorem anti_veiling_friction_threshold (m fee curvature posterior rate : K)
    (hm : 0 <= m) (bound : posterior <= 1) (friction : m <= fee)
    (cost : 0 < curvature) (pos : 0 < rate) :
    veilingPayoff m fee curvature posterior rate < veilingPayoff m fee curvature posterior 0 :=
  veiling_loss m fee curvature posterior rate
    (le_trans (mul_le_of_le_one_right hm bound) friction) cost pos

-- 4. Static plan rankings. No unilateral deviation appears in these formulas.
theorem treaty_beats_arms_race (v gap productivity race setup discount : K)
    (hd : discount < 1) (h : setup * (1 - discount) < race - gap / productivity) :
    (v - race) / (1 - discount) <
      (v - gap / productivity) / (1 - discount) - setup := by
  have pos := sub_pos.mpr hd
  have cancel (a : K) : a / (1 - discount) * (1 - discount) = a := by field_simp
  apply lt_of_mul_lt_mul_right _ pos.le
  rw [cancel, sub_mul, cancel]
  linarith

theorem treaty_beats_repression (v gap productivity efficiency loss setup discount : K)
    (hd : discount < 1) (h : gap / productivity - gap / efficiency < loss) :
    ((v - loss) - gap / efficiency) / (1 - discount) - setup <
      (v - gap / productivity) / (1 - discount) - setup := by
  exact sub_lt_sub_right (div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hd)) _
end

-- 5. A failure of surjectivity in some continuation of each context.
-- Nothing forces a particular history to follow one of those continuations.
open CategoryTheory

theorem myth_cannot_collapse_to_explanation {Ctx : Type u} [Category Ctx]
    (M : MythFunctor Ctx) (E : ExplanationFunctor Ctx)
    (e : Iso M.interp E.interp) : False := by
  refine Exists.elim (M.non_stabilizing E.settledAt) (fun d hd => ?_)
  refine Exists.elim hd (fun f hf => ?_)
  refine Exists.elim hf (fun y missing => ?_)
  refine Exists.elim ((E.stabilizes d f).surjective (e.hom.app d y)) (fun z hz => ?_)
  apply missing (e.inv.app E.settledAt z)
  have natural : e.inv.app d (E.interp.map f z) = M.interp.map f (e.inv.app E.settledAt z) :=
    congrFun (e.inv.naturality f) z
  rw [<- natural, hz]
  exact hom_inv_id_apply (e.app d) y

end Carse.Alignment

