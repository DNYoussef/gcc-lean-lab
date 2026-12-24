import Progression
import PhysicalStep

set_option autoImplicit false
namespace Application
noncomputable section
open StepValues Progression

-- This recursion carries the midpoint state in its own coordinates. It does
-- not re-encode after a step. At the end, invert the chart in physical units.
def raw (s start rate h : Real) : Nat -> Real
  | 0 => start ^ s
  | i+1 =>
    let u := raw s start rate h i
    u + h * Mechanism.rhs s rate (u + h / 2 * Mechanism.rhs s rate u)

def stage (s start rate h : Real) (i : Nat) : Real :=
  let u := raw s start rate h i
  u + h / 2 * Mechanism.rhs s rate u

def relative (s start rate h r : Real) (i : Nat) : Real :=
  |(raw s start rate h i) ^ (1/(r*s)) /
    (exactW start (rate*h) i) ^ (1/r) - 1|

variable {W rate h r d : Real}

-- If the physical target remains on the positive branch, both schemes
-- remain there, even when the signed increment is negative.
private theorem safe (hw : 0 < W) (hd : Ne d 0) (i : Nat)
    (he : 0 < exactW W d i) :
    0 < run B W d i /\ run B W d i <= run A W d i /\
    (d < 0 -> exactW W d i <= run B W d i) := by
  cases i with
  | zero => exact And.intro hw (And.intro le_rfl (fun _ => by simp [run, exactW]))
  | succ n =>
    cases lt_or_gt_of_ne hd with
    | inl hn =>
      have z := decreasing hn n he
      exact And.intro (he.trans z.1) (And.intro z.2.le (fun _ => z.1.le))
    | inr hp =>
      have z := increasing hw hp n
      exact And.intro z.1 (And.intro z.2.1.le (fun hn => False.elim (lt_asymm hp hn)))

private theorem before (hw : 0 < W) (hd : Ne d 0) (i : Nat)
    (he : 0 < exactW W d (i+1)) :
    0 < exactW W d i := by
  cases lt_or_gt_of_ne hd with
  | inl hn =>
    rw [Progression.next] at he
    linarith
  | inr hp =>
    unfold exactW
    positivity

structure Both (W rate h : Real) (n : Nat) : Prop where
  a : raw (3/2) W rate h n = (run A W (rate*h) n) ^ ((3:Real)/2)
  b : raw (3/4) W rate h n = (run B W (rate*h) n) ^ ((3:Real)/4)
  stages : forall i, i < n -> 0 < stage (3/2) W rate h i /\ 0 < stage (3/4) W rate h i

theorem carry (hw : 0 < W) (hd : Ne (rate*h) 0) (n : Nat)
    (he : 0 < exactW W (rate*h) n) : Both W rate h n := by
  induction n with
  | zero => exact Both.mk rfl rfl (fun i hi => False.elim (Nat.not_lt_zero i hi))
  | succ i ih =>
    have prior := before hw hd i he
    have prev := ih prior
    have s := safe hw hd i prior
    have valid : -run B W (rate*h) i < rate*h := by
      cases lt_or_gt_of_ne hd with
      | inl hn =>
        rw [Progression.next] at he
        linarith only [s.2.2 hn, he]
      | inr hp => linarith only [s.1, hp]
    have first := PhysicalStep.preserveA (rate := rate) (h := h) (s.1.trans_le s.2.1)
      (by linarith only [s.2.1, valid])
    have second := PhysicalStep.preserveB (rate := rate) (h := h) s.1 valid
    constructor
    { rw [raw, prev.a]
      exact first.2.2 }
    { rw [raw, prev.b]
      exact second.2.2 }
    { intro j hj
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl old => exact prev.stages j old
      | inr same =>
        subst j
        unfold stage
        rw [prev.a, prev.b]
        exact And.intro first.1 second.1 }

private theorem restored {s v : Real} (hv : 0 < v) (hr : Ne r 0) (hs : Ne s 0) :
    (v^s) ^ (1/(r*s)) = v^(1/r) := by
  rw [<- Real.rpow_mul hv.le, show s*(1/(r*s)) = 1/r by field_simp]

theorem comparison (hw : 0 < W) (hr : Ne r 0) (hd : Ne (rate*h) 0)
    (n : Nat) (he : 0 < exactW W (rate*h) (n+1)) :
    (0 < rate*h ->
      relative (3/2) W rate h r (n+1) < relative (3/4) W rate h r (n+1)) /\
    (rate*h < 0 ->
      relative (3/4) W rate h r (n+1) < relative (3/2) W rate h r (n+1)) := by
  have c := carry hw hd (n+1) he
  have s := safe hw hd (n+1) he
  unfold relative
  rw [c.a, c.b, restored (s.1.trans_le s.2.1) hr (by norm_num : Ne ((3:Real)/2) 0),
    restored s.1 hr (by norm_num : Ne ((3:Real)/4) 0)]
  exact And.intro (fun hp => chooseA hr hw hp n) (fun hn => chooseB hr hn n he)

#print axioms carry
#print axioms comparison
end
end Application
