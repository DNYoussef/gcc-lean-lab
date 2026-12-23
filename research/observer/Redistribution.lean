import Interaction
import Resolution
import Discovery.Green

/-! Recover information from redistribution of a conserved quantity.
Spatial weighting of output channels is an extra measurement assumption. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Redistribution
open Observer.UnifiedProbe Observer.Interaction QuantumInfo Matrix

/-- Pull the weighted excitation energies back through a gate with a ready
pointer. The weights need not themselves be energies. -/
def readout (D : Fiber) (U : Gate Bool) (l c r : Real) : Real :=
  trace (D.val * (U.transpose * energy l r (level c) * U).submatrix
    (fun i => (i,false)) (fun i => (i,false)))

def changeAt (D : Fiber) (g l c r : Real) :=
  readout D exchange (g*l) (g*c) (g*r) - readout D 1 (g*l) (g*c) (g*r)

set_option maxHeartbeats 1600000 in
/-- Both losses are computed from the joint gate, not posited as sinks. -/
theorem balance (D : Fiber) (g l c r : Real) :
    changeAt D g l c r = (parameter D).val * (g * (2*c-l-r) / 4) := by
  unfold changeAt readout
  conv_lhs => rw [<- state_parameter D]
  norm_num [state, Observer.Recovery.mixture, rho, effect, K, J, kroneckerMap_apply,
    trace, mul_apply, Fintype.sum_prod_type, energy, level, diagonal_apply, one_apply,
    exchange, axis, singlet, vecMulVec_apply]
  ring_nf
  have h := Real.sq_sqrt (show (0 : Real) <= 2 by norm_num)
  have h4 : Real.sqrt 2 ^ 4 = 4 := by
    calc
      _ = (Real.sqrt 2 ^ 2)^2 := by ring
      _ = 4 := by rw [h]; norm_num
  rw [h4, h]
  ring

/-- All affine weights, including total energy and first moment, are blind. -/
theorem blind (D : Fiber) (g b slope : Real) :
    changeAt D g (b-slope) b (b+slope) = 0 := by
  rw [balance]
  ring

/-- The inverse-distance kernel on the exterior axis of three sites
at -a, 0, a. The sign convention here is positive for a positive mass.
This is an assumed static readout, not a spacetime solution. -/
theorem exterior (D : Fiber) (g a R : Real) (ha : 0 < a) (hr : a < R) :
    changeAt D g (1/(R+a)) (1/R) (1/(R-a)) =
      -(parameter D).val * g * a^2 / (2 * R * (R-a) * (R+a)) := by
  have hR : 0 < R := lt_trans ha hr
  have hm : 0 < R-a := sub_pos.mpr hr
  have hp := add_pos hR ha
  rw [balance]
  field_simp
  ring

/-- Exact hidden parameter from the assumed exterior response. -/
theorem recover (D : Fiber) (g a R : Real) (hg : 0 < g) (ha : 0 < a) (hr : a < R) :
    -changeAt D g (1/(R+a)) (1/R) (1/(R-a)) *
      (2 * R * (R-a) * (R+a)) / (g*a^2) = (parameter D).val := by
  have hR : 0 < R := lt_trans ha hr
  have hm : 0 < R-a := sub_pos.mpr hr
  have hp := add_pos hR ha
  rw [exterior D g a R ha hr]
  field_simp

/-- Distinguish two states with bounded errors, missing and corrupted
reports. No independence or large sample approximation is used. -/
theorem distinguish {I : Type} [DecidableEq I] (D E : Fiber) (g : Real)
    (s : Finset I) (l c r err : I -> Real) (he : forall i, 0 <= err i) (e t : Nat) :
    Not (Arrivals.ambiguous s (fun i => changeAt D g (l i) (c i) (r i))
      (fun i => changeAt E g (l i) (c i) (r i)) err e t) <->
    e + 2*t < Resolution.count s err (fun i => g * (2*c i-l i-r i)/4)
      ((parameter D).val - (parameter E).val) := by
  apply Resolution.resolution _ _ _ _ _ _ he e t
  intro i
  dsimp only
  rw [balance, balance, sub_mul]

/- A one-dimensional lattice with unit spacing and time step. The
potential is a bookkeeping device for a signed perturbation. The face
flux is also the momentum variable in the second balance equation. -/
abbrev Field := Int -> Int -> Real

def dt (f : Field) (t x : Int) := f (t+1) x - f t x
def density (f : Field) (t x : Int) := 2*f t x - f t (x-1) - f t (x+1)
def flux (f : Field) (t x : Int) := dt f t (x+1) - dt f t x
def stress (f : Field) (t x : Int) := -dt (dt f) t x

/-- Local energy and momentum balances hold at every site and time,
including the switching steps. This is a difference law, not GR. -/
theorem local_balance (f : Field) (t x : Int) :
    dt (density f) t x + flux f t x - flux f t (x-1) = 0 /\
    dt (flux f) t x + stress f t (x+1) - stress f t x = 0 := by
  simp only [density, flux, stress, dt, sub_add_cancel]
  constructor <;> ring

def step (D : Fiber) (g : Real) (t x : Int) :=
  if 0 < t /\ x = 0 then g * (parameter D).val / 4 else 0

/-- One explicit extension of the gate's output to a locally balanced
history. No material model, energy condition or dynamics is inferred. -/
theorem realizes (D : Fiber) (g l c r : Real) (t : Int) :
    let q := density (step D g) t
    l * q (-1) + c * q 0 + r * q 1 =
      if 0 < t then changeAt D g l c r else 0 := by
  dsimp only
  rw [balance]
  by_cases h : 0 < t <;> norm_num [density, step, h]
  ring

theorem support (D : Fiber) (g : Real) (t x : Int) (h : x < -1 \/ 1 < x) :
    density (step D g) t x = 0 := by
  simp [density, step, show Ne (x-1) 0 by omega, show Ne (x+1) 0 by omega,
    show Ne x 0 by omega]

section Network
open Discovery.Green
variable {I : Type} [Fintype I] {A : I -> I -> Real}

/-- Weighted observation of a signed change in site energies. -/
def sample (w q : I -> Real) := Finset.univ.sum (fun i => w i * q i)

/-- Summing locally balanced transfers cannot detect a change in total. -/
theorem conserved_sum (sym : forall i j, A i j = A j i) (u : I -> Real) :
    sample (fun _ => 1) (lap A u) = 0 := by
  rw [sample, <- parts sym]
  simp [form]

/-- Reverse design on a finite symmetric network. Given a redistribution
equal to a graph Laplacian, no sensor with a smaller or equal Dirichlet
budget beats the source potential, which attains the bound. -/
theorem matched (sym : forall i j, A i j = A j i) (nn : forall i j, 0 <= A i j)
    (u w q : I -> Real) (law : q = lap A u)
    (budget : form A w w <= form A u u) :
    sample w q ^ 2 <= sample u q ^ 2 /\ sample u q = form A u u := by
  rw [law, sample, sample, <- parts sym, <- parts sym]
  have eq (v : I -> Real) :
      Discovery.Entropy.energy Prod.fst Prod.snd (weight A) v = form A v v := by
    simp only [Discovery.Entropy.energy, form, sq, mul_assoc]
  have h := form_sq nn w u
  rw [eq, eq] at h
  have hu : 0 <= form A u u := by
    unfold form
    apply Finset.sum_nonneg
    intro i _
    rw [mul_assoc, <- sq]
    exact mul_nonneg (weight_nn nn i) (sq_nonneg _)
  exact And.intro (h.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right budget hu)) rfl

/-- The three-channel gate also gives the response of a path graph.
The central potential sets the flow to the two other sites. -/
def path (i j : Fin 3) : Real := if (i = 1 \/ j = 1) /\ Ne i j then 1 else 0
def drive (D : Fiber) (g : Real) (i : Fin 3) :=
  if i = 1 then g * (parameter D).val / 4 else 0

theorem network_reading (D : Fiber) (g : Real) (w : Fin 3 -> Real) :
    sample w (lap path (drive D g)) = changeAt D g (w 0) (w 1) (w 2) := by
  rw [balance]
  norm_num [sample, lap, path, drive, Fin.sum_univ_succ,
    show Ne (2 : Fin 3) 1 by decide, show Ne (1 : Fin 3) 2 by decide]
  ring

def center (i : Fin 3) : Real := if i = 1 then 1 else 0

/-- One fixed sensor is optimal for every input, without knowing its
mixture weight. Its budget is the squared gradient on the two edges. -/
theorem best_reading (D : Fiber) (g : Real) (w : Fin 3 -> Real)
    (limit : form path w w <= form path center center) :
    changeAt D g (w 0) (w 1) (w 2) ^ 2 <= changeAt D g 0 1 0 ^ 2 := by
  have sym (i j) : path i j = path j i := by simp [path, or_comm, eq_comm]
  have nn (i j) : 0 <= path i j := by unfold path; split <;> norm_num
  have h := (matched sym nn center w _ rfl limit).1
  have response (v : Fin 3 -> Real) :
      changeAt D g (v 0) (v 1) (v 2) =
      (g * (parameter D).val / 4) * sample v (lap path center) := by
    rw [balance]
    norm_num [sample, lap, path, center, Fin.sum_univ_succ,
      show Ne (2 : Fin 3) 1 by decide, show Ne (1 : Fin 3) 2 by decide]
    ring
  have h0 := response center
  change changeAt D g 0 1 0 = _ at h0
  rw [response, h0, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end Network
end Observer.Redistribution
