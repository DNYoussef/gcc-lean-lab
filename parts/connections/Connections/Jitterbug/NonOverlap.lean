import Connections.Jitterbug.Motion

/-!
# The 66 non-overlap inequalities along the jitterbug (plan item 2.6, W5)

Source: the project's private notes (not published). They ask for the jitterbug path to be
formalized with 66 non-overlap inequalities, and the source does not define those
inequalities. We read the 66 as the `66 = C(12, 2)` unordered pairs of the twelve sites
(`pairs_card`), and use two definitions, both stated here because the source fixes neither:

* `NonOverlap p`: our equal-ball packing interpretation. Balls of diameter `sqrt 2` (the bar
  length) centred
  at the twelve sites have pairwise disjoint interiors, i.e. every pair `i < j` has squared
  distance at least `2`. Touching is allowed.
* `Distinct p`: the weakest reading. No two of the twelve sites coincide.

Results on the path `jitter t`, `t` in `[0, 1]` (the path of `Motion.lean`):

* `nonOverlap_iff`: `NonOverlap (jitter t)` holds exactly when `t <= icoTime = 1 - sqrt 2 / 2`.
  So all 66 hold from the cuboctahedron up to and including the icosahedron, and for every
  `t > icoTime` the inequality fails for the six CrossMath brace pairs (`brace_lengthSq`), for
  example sites `0` and `2`. There is no first failing parameter: the failure set
  `(icoTime, 1]` is open on the left, and `icoTime` is the last parameter where all 66 hold.
* `ico_contacts`: all 30 CrossMath bars (the 24 path bars plus the six braces) have squared
  distance `2` at `icoTime`, so at least 30 of the 66 inequalities hold with equality. The
  converse (that no other pair is at squared distance `2`) is not proved here.
* `distinct_iff`: `Distinct (jitter t)` holds exactly when `t < 1`; at `t = 1` the six brace
  pairs coincide (`jitter_one_braces`).

Not proved: non-overlap of the eight triangles as solid plates, or any other reading of
"nonoverlap" than the two above.

Idea of the argument. Along the path, `a = 1 - t` and `b = long a` satisfy `0 <= a <= b` and
`a^2 - a b + b^2 = 1`. Under those conditions every one of the 66 squared distances between
sites is at least `min 2 (4 a^2)` (`config_lower`, a finite case check where each case is a
linear inequality in `a^2, b^2, a b`). The six brace pairs have squared distance `4 a^2` and
the 24 path-bar pairs have squared distance `2`; both values occur, so the smaller is the exact
minimum over the 66 pairs. So the 66 inequalities hold exactly while `4 a^2 >= 2`, i.e.
`a >= sqrt 2 / 2`, i.e. `t <= icoTime`. The "only if" direction is read off the brace pair
(sites `0` and `2`), whose squared distance is exactly `4 a^2`.

Comparison with the literature. The "66 inequalities" and the equal-ball reading are this
project's own conventions (see above), not taken from a published statement. We interpret
them as one constraint per unordered pair, using balls of fixed diameter `sqrt 2`. We did not
find a published statement or proof of the cutoff `t <= icoTime` for this parametrized path
with that diameter in the sources consulted for `Motion.lean` (see its references).
-/

noncomputable section
namespace Connections.Jitterbug
open CrossMath.Rigidity CrossMath.Struts

/-- There are 66 unordered pairs of the twelve sites. -/
theorem pairs_card :
    (Finset.univ.filter fun x : Prod (Fin 12) (Fin 12) => x.1 < x.2).card = 66 := by
  decide

/-- Balls of diameter `sqrt 2` at the sites have disjoint interiors: all 66 pairs have squared
center distance at least `2` (touching is allowed). -/
def NonOverlap (p : Sites 12 3) : Prop := forall i j : Fin 12, i < j -> 2 <= lengthSq p i j

/-- No two of the twelve sites coincide. -/
def Distinct (p : Sites 12 3) : Prop := forall i j : Fin 12, i < j -> 0 < lengthSq p i j

/-- The six CrossMath braces have squared length `4 a^2`. -/
theorem brace_lengthSq (a b : Real) (k : Fin 6) :
    lengthSq (config a b) (bars (Fin.natAdd 24 k)).1 (bars (Fin.natAdd 24 k)).2 =
      4 * a ^ 2 := by
  have hb : bars (Fin.natAdd 24 k) = ![(0,2), (1,3), (4,6), (5,7), (8,9), (10,11)] k := by
    fin_cases k <;> rfl
  -- list the six brace pairs explicitly; each is two sites differing in one sign of `a`, at
  -- squared distance `(2 a)^2 = 4 a^2`
  rw [hb]
  fin_cases k <;> simp [lengthSq, config, Fin.sum_univ_three] <;> ring

set_option maxHeartbeats 2000000 in
/-- Every one of the 66 pairs of `config a b` is at squared distance at least
`min 2 (4 a^2)`, when `0 <= a <= b` and `a^2 - a b + b^2 = 1`. Each case is linear in the
monomials once `a^2 <= b^2` and `0 <= a b` are supplied. -/
theorem config_lower {a b : Real} (ha : 0 <= a) (hab : a <= b)
    (h : a ^ 2 - a * b + b ^ 2 = 1) (i j : Fin 12) (hij : i < j) :
    min 2 (4 * a ^ 2) <= lengthSq (config a b) i j := by
  -- the two side facts the case checks use: `a^2 <= b^2` (from `0 <= a <= b`) and `0 <= a b`
  have hsq : a ^ 2 <= b ^ 2 := by nlinarith
  have hp : 0 <= a * b := mul_nonneg ha (ha.trans hab)
  -- the 78 index pairs with `i >= j` are discarded. For the 66 pairs `i < j`: within one
  -- coordinate family a single sign flip gives `4 a^2` or `4 b^2` (the latter is at least
  -- `4 a^2` by `hsq`), and two flips give `4 (a^2 + b^2) = 4 (1 + a b) >= 2` (by `h` and `hp`);
  -- between families the squared distance is `2` or `2 + 4 a b >= 2`. After `min_le_iff`
  -- each case needs only one of the two bounds, and `linarith` checks it.
  rw [min_le_iff]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (simp [lengthSq, config, Fin.sum_univ_three]
       first
       | (left; linarith)
       | (right; linarith))

/-- On the path, for `0 <= t <= 1`, every pair of different labels `i < j` has squared distance at
least `min 2 (4 (1-t)^2)`, even if the sites coincide: `config_lower` applied with `a = 1 - t`
and `b = long a`, using `le_long` for `a <= b` and `long_rel` for the ellipse relation. -/
theorem jitter_lower {t : Real} (h0 : 0 <= t) (h1 : t <= 1) (i j : Fin 12) (hij : i < j) :
    min 2 (4 * (1 - t) ^ 2) <= lengthSq (jitter t) i j :=
  config_lower (by linarith) (le_long (by linarith) (by linarith))
    (long_rel (by nlinarith)) i j hij

/-- Three facts about `sqrt 2` used repeatedly: its square is `2`, it is nonnegative, and it is
at most `2`. -/
theorem sqrt_two_facts : Real.sqrt 2 ^ 2 = 2 /\ 0 <= Real.sqrt 2 /\ Real.sqrt 2 <= 2 := by
  have h2 := Real.sq_sqrt (show (0:Real) <= 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  exact And.intro h2 (And.intro h0 (by nlinarith))

/-- W5: for `0 <= t <= 1`, all 66 non-overlap inequalities hold exactly when `t <= icoTime`.
(Forward: the brace pair `0, 2` has squared distance `4 (1-t)^2`, which is `< 2` once
`1 - t < sqrt 2 / 2`. Backward: if `1 - t >= sqrt 2 / 2` then `4 (1-t)^2 >= 2`, so the lower
bound of `jitter_lower` is `2` for every pair.) -/
theorem nonOverlap_iff {t : Real} (h0 : 0 <= t) (h1 : t <= 1) :
    NonOverlap (jitter t) <-> t <= icoTime := by
  have h2 := sqrt_two_facts.1
  have hs0 := sqrt_two_facts.2.1
  have hs2 := sqrt_two_facts.2.2
  constructor
  -- NonOverlap => t <= icoTime. Take the pair (0, 2): its squared distance is `4 (1-t)^2`,
  -- which must be at least 2.
  . intro h
    have e := h 0 2 (by decide)
    have b := brace_lengthSq (1 - t) (long (1 - t)) 0
    rw [show bars (Fin.natAdd 24 (0 : Fin 6)) = (0, 2) from rfl] at b
    rw [jitter, b] at e
    -- if `t > icoTime` then `0 <= 1 - t < sqrt 2 / 2`; squaring (monotone on nonnegatives) gives
    -- `(1-t)^2 < 1/2`, so `4 (1-t)^2 < 2`, contradicting `e`; `nlinarith` combines the two
    by_contra hc
    have hs : 1 - t < Real.sqrt 2 / 2 := by unfold icoTime at hc; linarith
    have := mul_self_lt_mul_self (by linarith : (0:Real) <= 1 - t) hs
    nlinarith
  . intro ht i j hij
    have hs : Real.sqrt 2 / 2 <= 1 - t := by unfold icoTime at ht; linarith
    have hm := mul_self_le_mul_self (by linarith : (0:Real) <= Real.sqrt 2 / 2) hs
    have e := jitter_lower h0 h1 i j hij
    rwa [min_eq_left (by nlinarith)] at e

/-- W5, the weak reading: for `0 <= t <= 1`, the twelve sites are pairwise distinct exactly when
`t < 1`. (Forward: at `t = 1` the brace pair `0, 2` has squared distance `4 * 0 = 0`. Backward:
`jitter_lower` gives a positive lower bound `min 2 (4 (1-t)^2) > 0` when `t < 1`.) -/
theorem distinct_iff {t : Real} (h0 : 0 <= t) (h1 : t <= 1) :
    Distinct (jitter t) <-> t < 1 := by
  constructor
  . intro h
    have e := h 0 2 (by decide)
    have b := brace_lengthSq (1 - t) (long (1 - t)) 0
    rw [show bars (Fin.natAdd 24 (0 : Fin 6)) = (0, 2) from rfl] at b
    rw [jitter, b] at e
    -- if `t` is at least 1 then `t = 1` (since `t <= 1`); the brace `(0, 2)` then has squared
    -- distance zero, contradicting strict positivity
    by_contra hc
    have : t = 1 := by linarith
    subst this; norm_num at e
  . intro ht i j hij
    exact lt_of_lt_of_le (lt_min (by norm_num) (by nlinarith)) (jitter_lower h0 h1 i j hij)

/-- `icoTime = 1 - sqrt 2 / 2` lies in `[0, 1]`, since `0 <= sqrt 2 <= 2`. -/
theorem icoTime_mem : 0 <= icoTime /\ icoTime <= 1 := by
  have hs0 := sqrt_two_facts.2.1
  have hs2 := sqrt_two_facts.2.2
  unfold icoTime; constructor <;> linarith

/-- At the icosahedron all 30 CrossMath bars, braces included, have squared length `2`:
at least 30 of the 66 inequalities hold with equality. -/
theorem ico_contacts (k : Fin 30) :
    lengthSq (jitter icoTime) (bars k).1 (bars k).2 = 2 := by
  have h2 := sqrt_two_facts.1
  -- the 30 bars are the 24 path bars (indices below 24) and the 6 braces (indices from 24);
  -- split on which kind `k` is
  refine Fin.addCases (m := 24) (n := 6)
    (motive := fun k => lengthSq (jitter icoTime) (bars k).1 (bars k).2 = 2)
    (fun k => ?_) (fun k => ?_) k
  . exact jitter_bar icoTime_mem.1 icoTime_mem.2 k
  -- a brace: its squared length is `4 a^2` with `a = sqrt 2 / 2`, i.e. `4 * (2 / 4) = 2`
  . show lengthSq (jitter icoTime) (bars (Fin.natAdd 24 k)).1 (bars (Fin.natAdd 24 k)).2 = 2
    rw [jitter, brace_lengthSq, icoTime, sub_sub_cancel, div_pow, h2]; norm_num

end Connections.Jitterbug
