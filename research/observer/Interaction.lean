import SourceBridge
import Meeting

/-! An energy-exchanging detector for a pair of rebits at a meeting.
The pointer starts in state false. For a positive gap it reads its excitation after one local gate.
Free causal delivery, the Born rule and the ability to perform the gate
are inputs. No continuum field dynamics or gravitational coupling follows. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Interaction
open Matrix QuantumInfo Observer.UnifiedProbe Observer.SequentialProbe
open Observer.SourceBridge Observer.Gravity Observer.Meeting Observer.Frames

abbrev PairIndex := Prod Bool Bool
abbrev Site (A : Type) := Prod PairIndex A
abbrev Gate (A : Type) := Matrix (Site A) (Site A) Real

variable {A : Type} [Fintype A] [DecidableEq A]

def level (gap : Real) (b : Bool) := if b then gap else 0

/-- Two input gaps and an independent apparatus energy spectrum. -/
def energy (u v : Real) (E : A -> Real) : Gate A :=
  diagonal fun i => level u i.1.1 + level v i.1.2 + E i.2

/-- Pull the pointer back through the gate and restrict to the input
apparatus eigenstate. The pointer is diagonal in the apparatus basis. -/
def detector (U : Gate A) (ready : A) (out : A -> Real) : PairOp :=
  (U.transpose * diagonal (fun i : Site A => out i.2) * U).submatrix
    (fun x => (x,ready)) (fun x => (x,ready))

def singlet : PairIndex -> Real
  | (false,true) => Real.sqrt 2 / 2
  | (true,false) => -(Real.sqrt 2 / 2)
  | _ => 0

/-- Difference of the input singlet and the excited pointer with both
inputs in their ground state. -/
def axis (i : Site Bool) : Real :=
  if i.2 then (if i.1 = (false,false) then -1 else 0) else singlet i.1

def exchange : Gate Bool := 1 - vecMulVec axis axis

private theorem norm_axis : dotProduct axis axis = 2 := by
  norm_num [dotProduct, Fintype.sum_prod_type, axis, singlet]
  nlinarith only [Real.sq_sqrt (show (0 : Real) <= 2 by norm_num)]

theorem orthogonal : exchange.transpose * exchange = 1 := by
  have sq : vecMulVec axis axis * vecMulVec axis axis =
      vecMulVec axis axis + vecMulVec axis axis := by
    rw [vecMulVec_mul_vecMulVec, norm_axis]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, add_apply]
    ring
  rw [exchange, transpose_sub, transpose_one, transpose_vecMulVec, sub_mul,
    one_mul, mul_sub, mul_one, sq]
  abel

/-- The full additive energy is preserved for every input, including
coherences. The pointer has the same nonzero gap as the inputs when g > 0. -/
theorem conserved (g : Real) :
    energy g g (level g) * exchange = exchange * energy g g (level g) := by
  have level_one (i : Site Bool) :
      (level g i.1.1 + level g i.1.2 + level g i.2) * axis i = g * axis i := by
    cases i; rename_i p c
    cases p; rename_i a b
    cases a <;> cases b <;> cases c <;> simp [axis, level, singlet]
  rw [exchange, mul_sub, sub_mul, mul_one, one_mul]
  congr 1
  ext i j
  rw [energy, diagonal_mul, mul_diagonal, vecMulVec_apply]
  linear_combination axis j * level_one i - axis i * level_one j

theorem nonconstant (g : Real) (hg : 0 < g) :
    Ne (energy g g (level g) ((false,false),false) ((false,false),false))
       (energy g g (level g) ((false,false),true) ((false,false),true)) := by
  simp [energy, level, hg.ne]

def click := detector exchange false (level 1)

theorem click_effect : click = vecMulVec singlet singlet := by
  ext i j
  simp [click, detector, mul_apply, level, Fintype.sum_prod_type,
    exchange, vecMulVec_apply, axis, one_apply]

theorem probability (D : Fiber) :
    trace (D.val * click) = (parameter D).val / 2 := by
  conv_lhs => rw [<- state_parameter D, click_effect]
  norm_num [state, Observer.Recovery.mixture, rho, effect, K, J, kroneckerMap_apply,
    trace, mul_apply, Fintype.sum_prod_type, vecMulVec_apply, singlet, one_apply]
  ring_nf
  norm_num
  ring

theorem inserted (D : Fiber) :
    trace (forgetBit D.val * click) = 1/4 := by
  let p : Observer.DualReading.Prob := Subtype.mk (1/2) (by norm_num)
  rw [reset]
  change trace ((state p).val * click) = 1/4
  rw [probability, parameter_state]
  norm_num [p]

private theorem off_block {u v : Real} {E : A -> Real} {U : Gate A}
    (comm : energy u v E * U = U * energy u v E)
    (z : A) (out : A -> Real) (i j : PairIndex)
    (diff : Ne (level u i.1 + level v i.2) (level u j.1 + level v j.2)) :
    detector U z out i j = 0 := by
  rw [detector, submatrix_apply, mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [mul_diagonal, transpose_apply]
  have step (s : PairIndex) :=
    congrArg (fun B : Gate A => B k (s,z)) comm
  have a := step i
  have b := step j
  simp only [energy, diagonal_mul, mul_diagonal] at a b
  by_cases q : U k (i,z) = 0
  . rw [q, zero_mul, zero_mul]
  by_cases h : U k (j,z) = 0
  . rw [h, mul_zero]
  exfalso
  apply diff
  have hi := (mul_eq_zero.mp (show
      (level u k.1.1 + level v k.1.2 + E k.2 -
        (level u i.1 + level v i.2 + E z)) * U k (i,z) = 0 by
          linarith only [a])).resolve_right q
  have hj := (mul_eq_zero.mp (show
      (level u k.1.1 + level v k.1.2 + E k.2 -
        (level u j.1 + level v j.2 + E z)) * U k (j,z) = 0 by
          linarith only [b])).resolve_right h
  linarith only [hi,hj]

/-- Unequal positive gaps eliminate the hidden signal for *any* finite
apparatus spectrum with a definite initial energy and diagonal pointer. -/
theorem detuned {u v : Real} (hu : 0 < u) (hv : 0 < v) (ne : Ne u v)
    {E : A -> Real} {U : Gate A} (comm : energy u v E * U = U * energy u v E)
    (z : A) (out : A -> Real) :
    trace (K * detector U z out) = 0 := by
  have edge (i j : PairIndex)
      (diff : Ne (level u i.1 + level v i.2) (level u j.1 + level v j.2)) :=
    off_block comm z out i j diff
  have a := edge (false,false) (true,true) (by simp [level]; linarith)
  have b := edge (true,true) (false,false) (by simp [level]; linarith)
  have c := edge (false,true) (true,false) (by simpa [level] using Ne.symm ne)
  have d := edge (true,false) (false,true) (by simpa [level] using ne)
  norm_num [trace, mul_apply, Fintype.sum_prod_type, K, J, kroneckerMap_apply,
    a, b, c, d]

private theorem cross (U : Gate A) (orth : U.transpose * U = 1) (z : A)
    (out : A -> Real) (valid : forall a, 0 <= out a /\ out a <= 1)
    (i j : PairIndex) (ne : Ne i j) :
    abs (detector U z out i j + detector U z out j i) <= 1 := by
  let x (k : Site A) := U k (i,z)
  let y (k : Site A) := U k (j,z)
  have gram (a b : PairIndex) := congrArg (fun M : Gate A => M (a,z) (b,z)) orth
  have xx := gram i i
  have yy := gram j j
  have xy := gram i j
  simp only [mul_apply, transpose_apply, one_apply, Prod.mk.injEq, and_true,
    if_neg ne] at xx yy xy
  let f (k : Site A) := x k * out k.2 * y k + y k * out k.2 * x k - x k * y k
  have eq : detector U z out i j + detector U z out j i = Finset.univ.sum f := by
    conv_lhs =>
      rw [detector, submatrix_apply, submatrix_apply, mul_apply, mul_apply]
    simp only [mul_diagonal, transpose_apply, f, x, y, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, xy, sub_zero]
  rw [eq]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (b := Finset.univ.sum fun k => (x k * x k + y k * y k)/2)
  . apply Finset.sum_le_sum
    intro k _
    have a := mul_nonneg (valid k.2).1 (sq_nonneg (x k + y k))
    have b := mul_nonneg (sub_nonneg.mpr (valid k.2).2) (sq_nonneg (x k - y k))
    have c := mul_nonneg (valid k.2).1 (sq_nonneg (x k - y k))
    have d := mul_nonneg (sub_nonneg.mpr (valid k.2).2) (sq_nonneg (x k + y k))
    apply abs_le.mpr
    constructor <;> linarith only [a,b,c,d]
  simp only [x, y, <- Finset.sum_div, Finset.sum_add_distrib, xx, yy]
  norm_num

/-- Even on resonance only the coherence in the one-excitation sector
can contribute. Every bounded detector has at most half the contrast
of the unrestricted joint effect, whose trace against K is two. -/
theorem ceiling {u v : Real} (hu : 0 < u) (hv : 0 < v)
    {E : A -> Real} {U : Gate A} (comm : energy u v E * U = U * energy u v E)
    (orth : U.transpose * U = 1) (z : A)
    (out : A -> Real) (valid : forall a, 0 <= out a /\ out a <= 1) :
    abs (trace (K * detector U z out)) <= 1 := by
  have a := off_block comm z out (false,false) (true,true) (by simp [level]; linarith)
  have b := off_block comm z out (true,true) (false,false) (by simp [level]; linarith)
  have h := cross U orth z out valid (false,true) (true,false) (by decide)
  norm_num [trace, mul_apply, Fintype.sum_prod_type, K, J, kroneckerMap_apply, a, b]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h]

theorem sharp : trace (K * click) = 1 := by
  rw [click_effect]
  norm_num [trace, mul_apply, Fintype.sum_prod_type, K, J, kroneckerMap_apply,
    vecMulVec_apply, singlet]
  nlinarith only [Real.sq_sqrt (show (0 : Real) <= 2 by norm_num)]

/-- One destructive meeting and two classical destinations. In this
architecture, resonance and the travel deadline are jointly exact.
The criterion concerns a nonzero expectation contrast, not perfect
one-shot discrimination. The pointer gap is the first input gap. -/
theorem access_iff {V : Type} [NormedAddCommGroup V] [InnerProductSpace Real V]
    (x y : V) (T u v : Real) (hu : 0 < u) (hv : 0 < v) :
    (Exists fun m => both (0,x) (0,-x) m /\ reaches m (T,y) /\ reaches m (T,-y) /\
      Exists fun U : Gate Bool => U.transpose * U = 1 /\
        energy u v (level u) * U = U * energy u v (level u) /\
        Ne (trace (K * detector U false (level 1))) 0) <->
      Norm.norm x + Norm.norm y <= T /\ u = v := by
  constructor
  . intro h
    cases h; rename_i m hm
    refine And.intro ((deadline x y T).mp (Exists.intro m (And.intro hm.1
      (And.intro hm.2.1 hm.2.2.1)))) ?_
    cases hm.2.2.2; rename_i U ok
    by_contra ne
    exact ok.2.2 (detuned hu hv ne ok.2.1 false (level 1))
  intro h
  cases (deadline x y T).mpr h.1; rename_i m hm
  rw [<- h.2]
  exact Exists.intro m (And.intro hm.1 (And.intro hm.2.1 (And.intro hm.2.2
    (Exists.intro exchange (And.intro orthogonal (And.intro (conserved u)
      (show Ne (trace (K * click)) 0 by rw [sharp]; norm_num)))))))


/-- Mean energy change from state false. For g > 0 this is the
excitation probability from the ground state times the gap. -/
theorem gained (D : Fiber) (g : Real) :
    trace (D.val * detector exchange false (level g)) = g * (parameter D).val / 2 := by
  have eq : detector exchange false (level g) = HSMul.hSMul g click := by
    rw [click_effect]
    ext i j
    simp [detector, mul_apply, level, Fintype.sum_prod_type,
      exchange, vecMulVec_apply, axis, one_apply]
    ring
  rw [eq, Matrix.mul_smul, trace_smul, smul_eq_mul, probability]
  ring

/-- The total energy in the same experiment has no hidden signal.
This holds for every conserving orthogonal gate, even off resonance. -/
theorem total_blind (D : Fiber) (u v : Real) (E : A -> Real) (z : A)
    (U : Gate A) (orth : U.transpose * U = 1)
    (comm : energy u v E * U = U * energy u v E) :
    trace (D.val * (U.transpose * energy u v E * U).submatrix
      (fun x => (x,z)) (fun x => (x,z))) = (u+v)/2 + E z := by
  rw [Matrix.mul_assoc, comm, <- Matrix.mul_assoc, orth, one_mul]
  conv_lhs => rw [<- state_parameter D]
  norm_num [state, Observer.Recovery.mixture, rho, effect, K, J, kroneckerMap_apply,
    trace, mul_apply, Fintype.sum_prod_type, energy, level, diagonal_apply, one_apply]
  ring

/-- Optional single-event rest-frame law: only the detector's deposited
mean energy enters this source. A conserved total stress tensor is not
inferred from the gate's conservation of total excitation energy. -/
def deposit (g : Real) (D : Fiber) (_ : Unit) : SymForm :=
  SymForm.mk (g * trace (D.val * click)) 0 0 0 0 0 0 0 0 0

def depositOp (g : Real) (a : Setting Unit) : PairOp :=
  HSMul.hSMul (a.t^2 * g) click

theorem deposit_source (g : Real) : Source (deposit g) (depositOp g) := by
  intro D a
  rw [depositOp, Matrix.mul_smul, trace_smul, smul_eq_mul]
  simp only [readAt, deposit, SymForm.q]
  ring

theorem response (g k L : Real) (D : Fiber) (R : Unit -> SymForm)
    (sol : Solves R (deposit g D) k L) :
    readAt R (ray ()) = k*g*(parameter D).val/2 := by
  rw [reading sol, sourceAt, ray_null, deposit_source g D, depositOp,
    Matrix.mul_smul, trace_smul, smul_eq_mul, probability]
  simp only [ray]
  ring

end Observer.Interaction
