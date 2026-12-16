import Recon.Mixed
noncomputable section
namespace Recon.Mixed
open Finset
variable {I T : Type*} [Fintype I] {G H : Gram I} {d : ℝ} {f : ℕ → T} {p m : T}

/-- Every pair can be interchanged by an involutive isometry of the template. -/
def exchange (G : Gram I) :=
  ∀ i j, i ≠ j → ∃ σ : Equiv.Perm I, Function.Involutive σ ∧ σ i = j ∧ σ j = i ∧ permute G σ = G

def oddSigns (G : Gram I) :=
  ∀ i j, i ≠ j → (count G i j % 2 = 1 ↔ G i j = 1 ∨ G i j = -1)

theorem even_set (S : Finset I) (r : I → I) (inv : Function.Involutive r)
    (mem : ∀ k ∈ S, r k ∈ S) (free : ∀ k ∈ S, r k ≠ k) : S.card % 2 = 0 := by
  have e : ∑ _k ∈ S, (1 : ZMod 2) = 0 :=
    sum_involution (fun i _ => r i) (fun _ _ => by decide) (fun i u _ => free i u)
      mem (fun i _ => inv i)
  rw [sum_const,nsmul_eq_mul,mul_one] at e
  simpa only [ZMod.val_natCast,ZMod.val_zero] using congrArg ZMod.val e

theorem unique_flip (g : Signed G d) (i j k : I) (a : G i k = -d) (b : G j k = -d) :
    i = j := by
  rw [g.sym] at a b
  apply (diagonal g _ _).mp
  rw [(opposite g k i).mp a,b,neg_neg]

theorem zero_even (g : Signed G d) (a : Stable G d f p m) (i j : I)
    (S : Finset I) (hs : ∀ k, k ∈ S ↔ G i k = 0 ∧ G j k = 0 ∧
      label f G i k = p ∧ label f G j k = p) : S.card % 2 = 0 := by
  choose r hr using g.flip
  have neg (k l : I) : G l (r k) = -G l k := by rw [g.sym,hr,g.sym k]
  have inv : Function.Involutive r := fun k =>
    (diagonal g _ _).mp (by rw [hr,hr,g.diag,neg_neg])
  have e (l k : I) (z : G l k = 0) : label f G l (r k) = label f G l k := by
    rw [lsym f G l (r k),lsym f G l k]
    exact (a.zero k l (r k) (by rw [g.sym,z]) ((opposite g _ _).mpr (hr k))).symm
  apply even_set S r inv
  · intro k hk
    obtain ⟨u,v,w,x⟩ := (hs k).mp hk
    rw [hs,neg,neg,e i k u,e j k v,u,v,w,x]; simp
  · intro k _ eq
    have z := hr k k
    rw [eq,g.diag] at z
    linarith [g.big]

variable [DecidableEq I] [DecidableEq T]
abbrev marked (G : Gram I) (f : ℕ → T) (p : T) (i k : I) := i ≠ k ∧ label f G i k = p
def tally (G : Gram I) (f : ℕ → T) (p : T) (i j : I) :=
  (univ.filter fun k => marked G f p i k ∧ marked G f p j k).card

theorem parity (g : Signed G d) (a : Stable G d f p m) (sep : p ≠ m)
    (x : exchange G) (i j : I) (ne : i ≠ j) :
    tally G f p i j % 2 = count G i j % 2 := by
  let S := univ.filter fun k => marked G f p i k ∧ marked G f p j k
  let U := S.filter fun k => G i k = G j k
  let V := S.filter fun k => ¬ G i k = G j k
  have total : U.card + V.card = S.card := filter_card_add_filter_neg_card_eq_card _
  obtain ⟨σ,inv,si,sj,auto⟩ := x i j ne
  have act (l k : I) : G (σ l) (σ k) = G l k := congrFun (congrFun auto l) k
  have lc (l k : I) : label f G (σ l) (σ k) = label f G l k := by
    rw [label,← perm_count,auto]; rfl
  have mm (l k : I) : marked G f p (σ l) (σ k) ↔ marked G f p l k := by
    simp [marked,lc,σ.injective.eq_iff]
  have ev : V.card % 2 = 0 := by
    apply even_set V σ inv
    · intro k hk
      simp only [V,S,mem_filter,mem_univ,true_and] at hk ⊢
      have u := mm i k; have v := mm j k
      have s := act i k; have t := act j k
      rw [si] at u s; rw [sj] at v t
      exact ⟨⟨v.mpr hk.1.2,u.mpr hk.1.1⟩,by rw [s,t];exact Ne.symm hk.2⟩
    · intro k hk fixed
      have z := act i k
      rw [si,fixed] at z
      exact (mem_filter.mp hk).2 z.symm
  have eq : (U.filter fun k => G i k = 1) =
      univ.filter fun k => G i k = 1 ∧ G j k = 1 := by
    ext k
    simp only [U,S,mem_filter,mem_univ,true_and,marked]
    constructor
    · rintro ⟨⟨_,u⟩,v⟩; exact ⟨v,u.symm.trans v⟩
    rintro ⟨u,v⟩
    have b := g.big
    exact ⟨⟨⟨⟨by intro h; rw [h,g.diag] at u;linarith,a.pos i k u⟩,
      ⟨by intro h; rw [h,g.diag] at v;linarith,a.pos j k v⟩⟩,u.trans v.symm⟩,u⟩
  have ez : (U.filter fun k => ¬ G i k = 1).card % 2 = 0 := by
    apply zero_even g a i j
    intro k
    simp only [U,S,mem_filter,mem_univ,true_and,marked]
    constructor
    · rintro ⟨⟨⟨⟨ik,l⟩,⟨_,r⟩⟩,t⟩,nn⟩
      have zero : G i k = 0 := by
        rcases g.levels i k ik with e|e|e|e
        · exact (ne (unique_flip g i j k e (t.symm.trans e))).elim
        · exact (sep (l.symm.trans (a.neg i k e))).elim
        · exact e
        exact (nn e).elim
      exact ⟨zero,t.symm.trans zero,l,r⟩
    rintro ⟨u,v,l,r⟩
    have b := g.big
    exact ⟨⟨⟨⟨by intro h; rw [h,g.diag] at u;linarith,l⟩,
      ⟨by intro h; rw [h,g.diag] at v;linarith,r⟩⟩,u.trans v.symm⟩,by rw [u];norm_num⟩
  have split := filter_card_add_filter_neg_card_eq_card (s := U) (fun k => G i k = 1)
  rw [eq] at split
  change S.card % 2 = _
  unfold count
  omega


theorem decode (g : Signed G d) (a : Stable G d f p m) (sep : p ≠ m)
    (x : exchange G) (o : oddSigns G) (i j : I) (ne : i ≠ j) :
    G i j = 1 ↔ label f G i j = p ∧ tally G f p i j % 2 = 1 := by
  rw [parity g a sep x i j ne,o i j ne]
  constructor
  · exact fun t => ⟨a.pos i j t,Or.inl t⟩
  rintro ⟨l,e|e⟩
  · exact e
  exact (sep (l.symm.trans (a.neg i j e))).elim

theorem parity_restore (g : Signed G d) (h : Signed H d) (a : Stable G d f p m)
    (b : Stable H d f p m) (sep : p ≠ m) (x : exchange G) (y : exchange H)
    (o : oddSigns G) (u : oddSigns H) (eq : same f G H) : G = H := by
  have t (i j : I) : marked G f p i j ↔ marked H f p i j := by
    by_cases ne : i = j
    · simp [marked,ne]
    simp only [marked,eq i j ne]
  have c (i j : I) : tally G f p i j = tally H f p i j := by
    unfold tally
    congr 1
    ext k
    simp only [mem_filter,t]
  apply restore g h (fun r => r = 1) (by norm_num)
  intro i j ne
  apply propext
  dsimp only
  rw [decode g a sep x o i j ne,decode h b sep y u i j ne,eq i j ne,c]

theorem parity_iff (g : Signed G d) (a : Stable G d f p m)
    (x : exchange G) (o : oddSigns G) :
    (∀ H, Signed H d → Stable H d f p m → exchange H → oddSigns H →
      same f G H → G = H) ↔ p ≠ m := by
  constructor
  · intro ok loss
    obtain ⟨σ,s,bad⟩ := swap g a loss
    apply bad
    apply ok _ (relabel g σ) (perm_stable a σ) _ _ s
    · intro i j ne
      obtain ⟨τ,inv,r,l,e⟩ := x (σ i) (σ j) (σ.injective.ne ne)
      refine ⟨(σ.trans τ).trans σ.symm,fun k => ?_,by simp [r],by simp [l],?_⟩
      · simp [inv _]
      · funext i j
        simpa [permute] using congrFun (congrFun e (σ i)) (σ j)
    · intro i j ne
      rw [perm_count]
      exact o _ _ (σ.injective.ne ne)
  exact fun sep H h b y u eq => parity_restore g h a b sep x y o u eq

end Recon.Mixed
