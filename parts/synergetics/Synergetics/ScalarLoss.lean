import Synergetics.WalkFaces

/-!
# Counting excluded walk words

The difference of two survival counts measures walks that stay in a
background window but leave a second window. Two exits are incompatible
if every first exit leaves the other face out of reach, even after an
arbitrary prefix. This gives an exact additivity rule.

A word is a sequence of FCC moves. Count it only once even
if several prefixes fail a test. The difference `dropCount`
counts words allowed by the background window but rejected by
the added condition. Enlarging the background can increase
this loss. Relaxing the added test can decrease it.

The same counting idea appears in [AngrimanEtAl2020], Definition
2.1 and Proposition 2.2, for walks visiting a set. Here the
windows change after every move. The recursive condition `Apart`
gives a sufficient test for disjoint losses, turning the upper
bound for two failures into the equality `Apart.add`.

References
[AngrimanEtAl2020] Eugenio Angriman, Alexander van der Grinten, Aleksandar Bojchevski, Daniel
Zugner, Stephan Gunnemann and Henning Meyerhenke.
Group Centrality Maximization for Large-scale Graphs.
SIAM ALENEX, 56-69, 2020. doi:10.1137/1.9781611976007.5
Definition and proposition numbers refer to [AngrimanEtAl2019], p. 3.
[AngrimanEtAl2019] Eugenio Angriman, Alexander van der Grinten, Aleksandar Bojchevski, Daniel
Zugner, Stephan Gunnemann and Henning Meyerhenke.
Group Centrality Maximization for Large-scale Graphs. arXiv:1910.13874v1.
-/
set_option autoImplicit false
namespace Synergetics.FCC.History.Scalar
noncomputable section

/-- Require both windows at the current displacement. -/
def both (A B : Window) : Window := fun p => A p ∧ B p
/-- Admit every displacement. -/
def whole : Window := fun _ => True

/-- Count words lost by imposing the second window on walks allowed by the first. -/
def dropCount (n : Nat) (W A : Window) : Int :=
  (stay n W : Int) - stay n (both W A)

variable {n : Nat} {U V W A B : Window}

/-- Without restrictions every position in the word has twelve choices. -/
theorem whole_stay (n : Nat) : stay n whole = 12^n := by
  induction n with
  | zero => exact stay_zero _ trivial
  | succ n ih =>
    have e (d : Point) : pull d whole = whole := rfl
    rw [stay_step n whole trivial,Nat.pow_succ]
    simp only [moves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,e,ih]
    omega

/-- The unrestricted loss is the total word count less the number that stay inside. -/
theorem drop_whole (n : Nat) (A : Window) :
    dropCount n whole A = 12^n - (stay n A : Int) := by
  have e : both whole A = A := by funext p; simp [whole,both]
  rw [dropCount,whole_stay,e,Int.natCast_pow]
  rfl

/-- An extra restriction cannot create new admissible walks. -/
theorem drop_nonneg (n : Nat) (W A : Window) : 0 ≤ dropCount n W A := by
  have e : stay n (both W A) ≤ stay n W := stay_mono fun _ _ h => h.1
  unfold dropCount
  omega

/-- Weakening the added condition within reach can only decrease the loss. -/
theorem drop_antitone (W : Window) (h : ∀ p, Reach n p → A p → B p) :
    dropCount n W B ≤ dropCount n W A := by
  have e : stay n (both W A) ≤ stay n (both W B) :=
    stay_mono fun p hp ha => ⟨ha.1,h p hp ha.2⟩
  unfold dropCount
  omega

/-- Sum a four-term comparison over the same list of moves with multiplicity. -/
private theorem sum_four (l : List Point) (a b c d : Point → Nat)
    (h : ∀ p ∈ l, a p + b p ≤ c p + d p) :
    (l.map a).sum + (l.map b).sum ≤ (l.map c).sum + (l.map d).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have m := h x (by simp)
    have t := ih (fun q hq => h _ (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Enlarging the background window within reach can only increase the loss for a fixed test. -/
theorem drop_mono (A : Window) (h : ∀ p, Reach n p → U p → V p) :
    dropCount n U A ≤ dropCount n V A := by
  induction n generalizing A U V with
  | zero =>
    by_cases hu : U (0,0,0)
    · have hv := h _ (reach_zero _) hu
      by_cases ha : A (0,0,0)
      · simp only [dropCount,stay_zero _ hu,stay_zero _ hv,
          stay_zero (both U A) ⟨hu,ha⟩,stay_zero (both V A) ⟨hv,ha⟩,Int.le_refl]
      · have stop (W : Window) : ¬ both W A (0,0,0) := fun x => ha x.2
        simp only [dropCount,stay_zero _ hu,stay_zero _ hv,stay_fail _ _ (stop U),
          stay_fail _ _ (stop V),Int.le_refl]
    · have z := drop_nonneg 0 V A
      unfold dropCount at *
      rw [stay_fail _ _ hu]
      omega
  | succ n ih =>
    -- First decide whether the starting point is admitted in each background.
    by_cases hu : U (0,0,0)
    · have hv := h _ (reach_zero _) hu
      by_cases ha : A (0,0,0)
      -- When the added test permits the start, sum the shorter comparisons over the moves.
      · have s := sum_four moves (fun d => stay n (pull d U)) (fun d => stay n (pull d (both V A)))
            (fun d => stay n (pull d V)) (fun d => stay n (pull d (both U A))) (by
              intro p hp
              have step := ih (pull p A) (U := pull p U) (V := pull p V)
                (fun _ hq => h _ (reach_step hq hp))
              unfold dropCount at step
              change stay n (pull p U) + stay n (both (pull p V) (pull p A)) ≤
                stay n (pull p V) + stay n (both (pull p U) (pull p A))
              omega)
        unfold dropCount
        rw [stay_step _ _ hu,stay_step _ _ hv,stay_step _ (both U A) ⟨hu,ha⟩,
          stay_step _ (both V A) ⟨hv,ha⟩]
        omega
      · have stop (W : Window) : ¬ both W A (0,0,0) := fun x => ha x.2
        have s := stay_mono h
        unfold dropCount
        rw [stay_fail _ _ (stop U),stay_fail _ _ (stop V)]
        omega
    · have z := drop_nonneg (n+1) V A
      unfold dropCount at *
      rw [stay_fail _ _ hu]
      omega

/-- The joint restriction loses at most the sum of the separate losses. -/
theorem drop_union (n : Nat) (W A B : Window) :
    dropCount n W (both A B) ≤ dropCount n W A + dropCount n W B := by
  -- Apply the second test first to the restricted background and then to the original one.
  have s := drop_mono (n := n) (U := both W A) (V := W) B (fun _ _ h => h.1)
  have e : both W (both A B) = both (both W A) B := by funext p; simp only [both,and_assoc]
  unfold dropCount at *
  rw [e]
  omega

/-- Recursively rule out a word violating both tests, including a failure at the current point. -/
def Apart : Nat → Window → Window → Prop
  | 0, A, B => A (0,0,0) ∨ B (0,0,0)
  | n+1, A, B =>
      (¬ A (0,0,0) → ∀ p, Reach (n+1) p → B p) ∧
      (¬ B (0,0,0) → ∀ p, Reach (n+1) p → A p) ∧
      ∀ d ∈ moves, Apart n (pull d A) (pull d B)

/-- A test apart from each of two others is also apart from their conjunction. -/
theorem Apart.pair (u : Apart n A U) (v : Apart n A V) : Apart n A (both U V) := by
  induction n generalizing A U V with
  | zero =>
    rw [Apart] at u v ⊢
    exact u.elim Or.inl (fun a => v.elim Or.inl (fun b => .inr ⟨a,b⟩))
  | succ n ih =>
    rw [Apart] at u v ⊢
    refine ⟨fun h p hp => ⟨u.1 h p hp,v.1 h p hp⟩,?_,fun d hd => ih (u.2.2 d hd) (v.2.2 d hd)⟩
    intro h
    by_cases t : U (0,0,0)
    · exact v.2.1 (fun g => h ⟨t,g⟩)
    · exact u.2.1 t

/-- A condition satisfied on every bounded displacement excludes no words. -/
private theorem drop_null (W : Window) (h : ∀ p, Reach n p → A p) : dropCount n W A = 0 := by
  have e : stay n (both W A) = stay n W :=
    stay_congr fun p hp => ⟨fun a => a.1,fun u => ⟨u,h p hp⟩⟩
  rw [dropCount,e,Int.sub_self]

/-- Under recursive separation the losses add exactly for any background window. -/
theorem Apart.add (W : Window) (s : Apart n A B) :
    dropCount n W (both A B) = dropCount n W A + dropCount n W B := by
  induction n using Nat.strongRecOn generalizing W A B with
  | ind n ih =>
  -- Separate failures already forced at the starting point.
  by_cases start : W (0,0,0)
  · by_cases ha : A (0,0,0)
    · by_cases hb : B (0,0,0)
      · cases n with
        | zero =>
          simp only [dropCount,stay_zero _ start,stay_zero (both W A) ⟨start,ha⟩,
            stay_zero (both W B) ⟨start,hb⟩,stay_zero (both W (both A B)) ⟨start,ha,hb⟩]
          decide
        | succ n =>
          -- If both tests pass, the shifted windows inherit separation after every first move.
          have step (p : Point) (hp : p ∈ moves) :
              stay n (pull p W) + stay n (pull p (both W (both A B))) =
              stay n (pull p (both W A)) + stay n (pull p (both W B)) := by
            have q := ih n (Nat.lt_succ_self _) (A := pull p A) (B := pull p B) (W := pull p W)
            rw [Apart] at s
            have r := q (s.2.2 _ hp)
            unfold dropCount at r
            change stay n (pull p W) + stay n (both (pull p W) (both (pull p A) (pull p B))) =
              stay n (both (pull p W) (pull p A)) + stay n (both (pull p W) (pull p B))
            omega
          have e := sum_four moves (fun d => stay n (pull d W))
            (fun d => stay n (pull d (both W (both A B)))) (fun d => stay n (pull d (both W A)))
            (fun d => stay n (pull d (both W B))) (fun p hp => Nat.le_of_eq (step p hp))
          have lo := drop_union n.succ W A B
          refine Int.le_antisymm lo ?_
          unfold dropCount
          rw [stay_step _ _ start,stay_step _ (both W A) ⟨start,ha⟩,
            stay_step _ (both W B) ⟨start,hb⟩,stay_step _ (both W (both A B)) ⟨start,ha,hb⟩]
          omega
      -- Failure at the start forces the other test throughout the available range.
      · have z : ∀ p, Reach n p → A p := by
          cases n with
          | zero => intro p hp; rw [reach_start hp]; exact ha
          | succ n => rw [Apart] at s; exact s.2.1 hb
        rw [drop_null W z]
        unfold dropCount
        rw [stay_fail _ (both W (both A B)) (fun h => hb h.2.2),stay_fail _ (both W B) (fun h => hb h.2)]
        omega
    · have z : ∀ p, Reach n p → B p := by
        cases n with
        | zero => intro p hp; rw [reach_start hp]; rw [Apart] at s; exact s.resolve_left ha
        | succ n => rw [Apart] at s; exact s.1 ha
      rw [drop_null W z]
      unfold dropCount
      rw [stay_fail _ (both W (both A B)) (fun h => ha h.2.1),stay_fail _ (both W A) (fun h => ha h.2)]
      omega
  · have z (T : Window) : dropCount n W T = 0 := by
      rw [dropCount,stay_fail _ _ start,stay_fail _ (both W T) (fun h => start h.1),Int.sub_self]
    rw [z,z,z,Int.add_zero]

end
end Synergetics.FCC.History.Scalar
