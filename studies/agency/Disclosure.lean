import TripleCore

set_option autoImplicit false
namespace Carse.Study.Disclosure
open Carse.Core Carse.Alignment.RatchetAndCore

variable {u v w f : Real}

def Domain (u v w f : Real) : Prop :=
  0 <= u /\ u <= 1 /\ 0 <= v /\ v <= 1 /\ 0 <= w /\ w <= 1 /\
  2 < u + v + w /\ 0 <= f /\ f <= 1 - u

/-- Only early permits a certificate. Silence always selects the same split. -/
def Credible (u v w f : Real) (sent silent : Split) : Prop :=
  Safe 1 f (Claims.mk 0 0 0 u 0 0) sent /\
  Safe 1 f (Claims.mk 0 0 0 0 v 0) silent /\
  Safe 1 f (Claims.mk 0 0 0 0 0 w) silent

noncomputable def report (u : Real) := Split.mk (u/2) (u/2) (1-u)
noncomputable def quiet (v w : Real) := Split.mk (1-v) (1-w) (v+w-1)

theorem attained (h : Domain u v w f) :
    Credible u v w f (report u) (quiet v w) /\
    (quiet v w).z - (report u).z = u + v + w - 2 := by
  unfold Domain at h
  dsimp only [Credible, Safe, InCore3, report, quiet]
  repeat' first | constructor | linarith

theorem lower_bound {p q : Split} (h : Credible u v w f p q) :
    u + v + w - 2 <= q.z - p.z := by
  dsimp only [Credible, Safe, InCore3] at h
  linarith

theorem suppressed {p q : Split} (d : Domain u v w f) (h : Credible u v w f p q) :
    q.x + q.y < u := by
  unfold Domain at d
  dsimp only [Credible, Safe, InCore3] at h
  linarith

/-- Payment comes from outside. Loss applies only to a suppressed early event. -/
theorem weak_iff (d : Domain u v w f) (payment loss cost : Real) :
    (Exists fun p => Exists fun q => Credible u v w f p q /\
      q.z - loss <= p.z + payment - cost) <->
    u + v + w - 2 + cost <= payment + loss := by
  constructor
  . intro ok
    cases ok
    rename_i p hp
    cases hp
    rename_i q hq
    have h := hq.1
    have hpay := hq.2
    linarith [lower_bound h]
  intro h
  exact Exists.intro _ (Exists.intro _ (And.intro (attained d).1 (by linarith [(attained d).2])))

theorem strict_iff (d : Domain u v w f) (payment loss cost : Real) :
    (Exists fun p => Exists fun q => Credible u v w f p q /\
      q.z - loss < p.z + payment - cost) <->
    u + v + w - 2 + cost < payment + loss := by
  constructor
  . intro ok
    cases ok
    rename_i p hp
    cases hp
    rename_i q hq
    have h := hq.1
    have hpay := hq.2
    linarith [lower_bound h]
  intro h
  exact Exists.intro _ (Exists.intro _ (And.intro (attained d).1 (by linarith [(attained d).2])))

#print axioms attained
#print axioms lower_bound
#print axioms suppressed
#print axioms weak_iff
#print axioms strict_iff
end Carse.Study.Disclosure
