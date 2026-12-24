# Which fixed odds multiplier comes closest to halving a probability?

Choose one positive multiplier before seeing the prior. The prior may
be anywhere from one third to two thirds, including the endpoints.
Measure the largest absolute difference in natural log odds between
the updated probability and half the prior.

**The unique best multiplier is the square root of one tenth.**
The exact worst error is the natural log of four times that multiplier.
If the multiplier must be at least one third, one third uniquely minimizes
the error, giving log(4/3). The two errors are about 0.235 and 0.288
respectively. These decimals are numerical approximations. Lean checks
the exact expressions and inequalities.

## What changes at the two endpoints?

For prior p, the odds are `p/(1-p)`. Multiplying them by r gives a
posterior probability of `r*p/(r*p+1-p)`. Compare the posterior odds
with the odds of the target probability `p/2`. The [endpoints](OddsOptimum.lean#L55-L57)
calculation gives these ratios.

| Prior | Target probability | Posterior odds divided by target odds | Multiplier that hits this target |
| --- | --- | --- | --- |
| 1/3 | 1/6 | 5r/2 | 2/5 |
| 2/3 | 1/3 | 4r | 1/4 |

Both probabilities stay strictly inside (0,1) by [interior](OddsOptimum.lean#L26-L31).
This lets
[logLoss](OddsOptimum.lean#L34-L41) replace a difference of logs by the
log of a ratio. The [ratioFormula](OddsOptimum.lean#L43-L53) gives
`r*(2-p)/(1-p)`. To see by hand why this increases with p, rewrite it
as `r*(1 + 1/(1-p))`. The denominator shrinks while staying positive.
Lean checks the needed bound directly. The larger absolute endpoint
error covers the entire interval by [bounds](OddsOptimum.lean#L60-L79).

The [exactMatches](OddsOptimum.lean#L82-L85) differ. To balance the
errors, take the geometric mean of 2/5 and 1/4. At that multiplier the
two ratios multiply to one, so the logs are equal in magnitude and
opposite in sign ([balance](OddsOptimum.lean#L97-L104)).
[attained](OddsOptimum.lean#L107-L115) checks both extremes.
Any smaller multiplier worsens the left endpoint. Any larger multiplier
worsens the right endpoint. Together [unique](OddsOptimum.lean#L118-L131)
and [unrestricted](OddsOptimum.lean#L134-L144) give the strict comparison
and the exact condition for meeting the optimal tolerance.

## Why did one third appear before?

The earlier [carry_minimax](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/connected/Matching%20equations/SaturationAndOdds.lean#L73-L76)
assumes a multiplier of at least one third. The square root of one tenth
lies below that floor ([location](OddsOptimum.lean#L89-L94)).
[floorValue](OddsOptimum.lean#L147-L155) compares the errors at the two optima.
[aboveFloor](OddsOptimum.lean#L158-L163) proves strict loss for any larger
multiplier. [restricted](OddsOptimum.lean#L166-L169) gives the comparison
including equality at the floor.

Try 5/16. The endpoint ratios are 25/32 and 5/4. The larger absolute log
is log(32/25), strictly below log(4/3) because 32/25 is smaller than
4/3. [checkFraction](OddsOptimum.lean#L172-L184) checks this example.

This is a result about one fixed likelihood ratio and absolute log-odds
error. Allow a different ratio for each prior and the last column of
the table gives separate exact matches at the endpoints. Probability error,
sampling uncertainty and solver runtime require separate comparisons.

## Recheck

[OddsOptimum.lean](OddsOptimum.lean) imports only Mathlib. Use the
gcc-lean-lab project root, Lean 4.28.0 and the compiled Mathlib revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` pinned in lake-manifest.json.

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/OddsOptimum.lean

The original 187 lines should exit successfully with no output. For an
axiom check, append the block below to a disposable copy. Run the same
command with that copy's path. Expect exit code zero and 15 reports.
The local check gave only `propext`, `Classical.choice` and `Quot.sound`.
Reject any additional axiom, including `sorryAx`.

```lean
#print axioms Connections.OddsOptimum.interior
#print axioms Connections.OddsOptimum.logLoss
#print axioms Connections.OddsOptimum.ratioFormula
#print axioms Connections.OddsOptimum.endpoints
#print axioms Connections.OddsOptimum.bounds
#print axioms Connections.OddsOptimum.exactMatches
#print axioms Connections.OddsOptimum.location
#print axioms Connections.OddsOptimum.balance
#print axioms Connections.OddsOptimum.attained
#print axioms Connections.OddsOptimum.unique
#print axioms Connections.OddsOptimum.unrestricted
#print axioms Connections.OddsOptimum.floorValue
#print axioms Connections.OddsOptimum.aboveFloor
#print axioms Connections.OddsOptimum.restricted
#print axioms Connections.OddsOptimum.checkFraction
```

For two deliberate failures, append the next block to a fresh copy and
rerun. Expect a nonzero exit with exactly two unsolved goals, both reduced
to false. The first `norm_num` cannot prove that 1/3 is at most 5/16.
The last tries to equate 25/32 with 5/4 by using the other endpoint's
value. When appended without a blank line, Lean reports the failures at
lines 190 and 191, the latter at the start of the second proof. An error
in any original line fails the check.

```lean
open Connections.OddsOptimum
example : worst (1/3) <= worst (5/16) := by
  exact (restricted (r := 5/16) (by norm_num))
example : ratio (5/16) (1/3) = 5/4 := by
  rw [(endpoints (r := 5/16) (by norm_num)).1]
  norm_num
```
