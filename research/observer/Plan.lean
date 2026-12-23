import Meeting

/-! One meeting consumes one preparation. Only its classical result is
copied. The measurement is fixed before the calls. Inactive transmitters
send a zero baseline. All error budgets are per receiver. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Plan
open Observer.Meeting Observer.Frames Observer.Arrivals Observer.Records
open Observer.Combined Observer.RelativityInfo Finset
open scoped Classical

variable {V I J : Type} [NormedAddCommGroup V] [InnerProductSpace Real V]
  [Fintype I] [DecidableEq I] [DecidableEq J]

def active (m : Prod Real V) (tx : I -> Prod Real V) (i : I) : Bool :=
  decide (reaches m (tx i))

def decodes (m : Prod Real V) (tx : I -> Prod Real V) (err : I -> Real)
    (e t : Nat) (r : Prod Real V) : Prop :=
  Not (ambiguous (available tx r)
    (reading (active m tx) 0 0 true) (reading (active m tx) 0 0 false) err e t)

def paths (m : Prod Real V) (tx : I -> Prod Real V) (err : I -> Real)
    (r : Prod Real V) : Finset I :=
  univ.filter (fun i => reaches (tx i) r /\ reaches m (tx i) /\ 2 * err i < 1)

theorem decode_iff (m : Prod Real V) (tx : I -> Prod Real V) (err : I -> Real)
    (ok : forall i, 0 <= err i) (e t : Nat) (r : Prod Real V) :
    decodes m tx err e t r <-> e + 2*t < (paths m tx err r).card := by
  unfold decodes
  rw [accessible_joint tx r _ _ _ (fun _ => by exact Matrix.isSymm_zero) err ok]
  simp [available,active,paths,filter_filter]

/-- A positive probability of responding requires a readable record.
On a singleton call that site's probability must be one. -/
def works (a b m : Prod Real V) (tx : I -> Prod Real V) (err : I -> Real)
    (e t : Nat) (call reply : J -> Prod Real V) (s : Finset J) : Prop :=
  both a b m /\ Exists fun p => Policy call reply s p /\
    forall j u, Membership.mem s j -> HasSubset.Subset u s -> 0 < p j u ->
      decodes m tx err e t (reply j)

theorem criterion (a b m : Prod Real V) (tx : I -> Prod Real V) (err : I -> Real)
    (ok : forall i, 0 <= err i) (e t : Nat) (call reply : J -> Prod Real V)
    (s : Finset J) :
    works a b m tx err e t call reply s <->
      both a b m /\ covers call reply s /\
        forall j, Membership.mem s j -> e + 2*t < (paths m tx err (reply j)).card := by
  constructor
  . intro h
    cases h.2
    rename_i p hp
    refine And.intro h.1 (And.intro (necessary call reply hp.1) ?_)
    intro j hj
    have sub := singleton_subset_iff.mpr hj
    have total := hp.1.total {j} sub (singleton_nonempty j)
    rw [sum_eq_single_of_mem j hj] at total
    . exact (decode_iff _ _ _ ok _ _ _).mp
        (hp.2 j {j} hj sub (by rw [total]; exact zero_lt_one))
    . intro k hk ne
      exact hp.1.silent k _ hk (by simpa using ne)
  . intro h
    cases sufficient call reply s h.2.1
    rename_i p hp
    exact And.intro h.1 (Exists.intro p (And.intro hp.1
      (fun j _ hj _ _ => (decode_iff _ _ _ ok _ _ _).mpr (h.2.2 j hj))))

/-- Duplicate reports only protect the classical transmission. -/
theorem duplicate (m r : Prod Real V) (n e t : Nat) (eps : Real)
    (lo : 0 <= eps) (hi : 2 * eps < 1) :
    decodes m (fun _ : Fin n => m) (fun _ => eps) e t r <->
      reaches m r /\ e + 2*t < n := by
  rw [decode_iff _ _ _ (fun _ => lo)]
  have self : reaches m m := by simp [reaches,light_cone]
  by_cases h : reaches m r <;> simp [paths,h,self,hi]

/-- The two receivers need the same label. They have separate classical
channels with the same parameters. There is no response selection here. -/
theorem two_receivers (x y : V) (T : Real) (n e t : Nat) (eps : Real)
    (lo : 0 <= eps) (hi : 2 * eps < 1) :
    (Exists fun m => both (0,x) (0,-x) m /\
      decodes m (fun _ : Fin n => m) (fun _ => eps) e t (T,y) /\
      decodes m (fun _ : Fin n => m) (fun _ => eps) e t (T,-y)) <->
    Norm.norm x + Norm.norm y <= T /\ e + 2*t < n := by
  rw [<- deadline]
  simp only [duplicate _ _ _ _ _ _ lo hi]
  constructor
  . intro h
    cases h
    rename_i m p
    exact And.intro (Exists.intro m (And.intro p.1 (And.intro p.2.1.1 p.2.2.1))) p.2.1.2
  . intro h
    cases h.1
    rename_i m p
    exact Exists.intro m (And.intro p.1 (And.intro
      (And.intro p.2.1 h.2) (And.intro p.2.2 h.2)))

end Observer.Plan
#print axioms Observer.Plan.decode_iff
#print axioms Observer.Plan.criterion
#print axioms Observer.Plan.duplicate
#print axioms Observer.Plan.two_receivers
