# One more state power

This adds a single setting to B109. Keep ordinary time, transform the
state by the power eight fifths and take one explicit midpoint step.
All 100 old charts with every positive whole step count remain eligible.
The option named none denotes the new setting. Every some i denotes an
old setting. The old index 57 means square state in one step. Index 455
means ordinary state in five steps.

| Accounting | New setting | Square | Ordinary | Frontier | Strict moves |
| --- | --- | --- | --- | --- | --- |
| Reduced | 9, 2 | 13, 4 | 47, 2 | New | New |
| Literal | 49, 9 | 49, 9 | 225, 0 | All three | Ordinary |

Each bill lists work then size. Passing the one part per million target
earns full accuracy credit. A setting on the frontier passes and no
passer weakly improves both costs while strictly improving at least one.
A strict winner passes and each different passing setting loses on at
least one cost. Under the literal wrapper, moving between the two
changed states costs nothing extra in either measure. Each therefore
prevents the other from winning the strict test.

## Where the claims enter

* B109Physical.straight proves the transformed slope is one fifth along
  a positive solution. OnePower.midpoint checks positivity of both stage
  and finish, and exact equality after the inverse power. OnePower.endpoint
  connects this result to any qualifying solution using B109Physical.endpoint.
  OnePower.passes uses the positive witness in PhysicalBoth to check the target.
* OnePower.frontiers and OnePower.strictMoves hold for every assignment
  of the remaining old outcomes. EveryCount.rest with AllCounts.classify
  bounds every old passer. Under literal accounting the new bill equals
  the square bill, so the proof projects both to 57 for frontier membership
  while preserving distinct identities when it tests strict moves.
* The charges for the added setting follow the stated program costs.
  Reduced charges are two for the step
  setup, two for state maps and five for the midpoint update. Size counts
  two maps. The literal wrapper charges five plus 44 with size nine.
  These are model inputs. No instruction timing, code-generation cost,
  roundoff bound or optimality over other new powers is proved.

## The original question and the added checks

Both old results cover explicit midpoint with ten selected charts per
axis. Decision.optima and Decision.opposite32 allow only 1, 2, 4 or 8
equal steps. AllCounts.optima allows every positive count. The new
option above is absent from both menus.

[Bindings](Bindings.lean) checks all 14 new grid labels against the
stated recurrences. The partition proof covers the 58 reused rows
and 14 new rows. The [price comparison](PriceRule.lean) evaluates
the two prices. [Anchors](Anchors.lean) proves a safe exclusion rule.
For each passing choice to be removed, retain one passing choice
costing strictly less on one measure and no more on the other.
Keep equal bills. A winning choice on one problem can fail on another.

The [extra power proof](OnePower.lean) adds one setting only. Its
reduced bill saves 38 operations over five ordinary steps and four
over a single square step. Both numbers use unit operation prices,
a precomputed constant and the midpoint update. A direct formula
can skip that update.

## Replay

Supply the local package index for Lean 4.28.0 with the Mathlib
checkout and prebuilt dependencies in the [cost guide](../costs/README.md).
Keep this folder beside the original 33 modules in Proofs or costs.

    python -I -B verify.py path/to/packages.json

The verifier rebuilds all 37 sources. It rejects a wrong winning index
and a swapped power at row 205. The negative test files are generated
in the temporary build only. Look for EXTENDED_OK 37 modules.
