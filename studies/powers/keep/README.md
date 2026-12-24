# When can one equation tell us which charts to keep?

Protecting a single chart worked on the 96 earlier trips when an exact
clock and the leading error rule were available. This new challenge
forces two state rules to give different answers and sometimes removes
the exact clock from the menu. It uses synthetic data from the same
positive-variable family. It is a local check of a proposed deletion.

## What was fixed

Read the [design](Plan.md), [prediction](Prediction.md) and
[inputs](Inputs.csv). The dated working notes describe a local freeze.
The [checksums](Before.sha256) identify the design. On their own, hashes
cannot establish chronology. Each of 18 equations contributes a forward
and a reverse trip with the same initial state. These pairs are dependent.

The proposed deletion removes all 128 counts for each of 86 through
89 and 96 through 99. Each chart is a pair of time and state powers.
The policies rescue subsets of that block. We evaluated every option,
including all the ones we propose omitting.

The rule for an exact clock minimizes the magnitude of the leading
state error term. See the [earlier derivation](Leading%20term/README.md).
The [sign check](Leading%20term/check.py) treats only selected powers.
It cannot rank all other choices or guarantee finite-step pass decisions.

## What failed

On 36 trips, discarding the block unchanged removes at least one
original tradeoff on 20. Choosing the nearest clock with the leading
state choice still loses four trips, arising from two equations. The
[before and after prices](Atlas.csv) also show why recording only
prices loses information. K018 and K036 lose one of two tied winners
in the reduced bill. The price stays unchanged.

The nearest clock row was protected on all 36 trips in rule 5.
This retained every original tradeoff and every cheapest passing
setting after marking 18,432 of 460,800 candidates for removal.
Each preferred clock lies in the block and is no farther than one
sixteenth from a match. There is no guarantee for other equations.

After the original six policies were scored we asked a different
question. Can one fixed list remove the same four charts on every
trip? Of 70 choices, none keeps every member of the six original
lists on the entire panel. Permitting a separate four-chart list
for each nearest clock gives 25 successful choices among 4,900.
A state-only grouping also works on this panel. This is a descriptive
comparison, not another prediction.

## Verify

From this directory use CPython 3.10.21 and the standard library.
See the [reference Windows build](../README.md#reference-python-build).
Keep the sibling grid, forecast and clocks directories in place.

    python -I -S -B freeze.py
    python -I -S -B "Leading term/check.py"
    python -I -S -B check.py

Expect BEFORE_OK, CLOCK_PERTURBATION_OK and KEEP_OK. The final command
takes several minutes. It pins the [earlier grid enumerator](../grid/verify.py)
and solver dependencies, checks all [reference intervals](Endpoints/README.md)
and regenerates the [three full data files](Results.sha256) in memory.
The rank ordering and joint pass decision must agree at both ends of
each reference bracket. Run the [recount](Recount/recount.py), [price check](catalog.py)
and [equal deletion check](equal.py) through check.py. They need temporary
files such as Keys.csv that the driver generates. The paired computations are
temporary. The [per-trip losses](Recount/Trips.csv),
[group totals](Recount/Totals.csv) and small price atlas remain in Git together with the design and checksums.
The equal deletion check rejects the reversed clock choices.
It covers K only. The additional test of a historical fixed choice on K
is outside the replay supplied here.

The [finite preservation proof](../evidence/Preservation/README.md)
states the logical test for each list. The grid, arithmetic model and
measured memberships are separate from the Lean proof. No account
access, live optimizer, training or held-out study data enter this replay.

The public-edition checksums cover the distributed plan. The [edition note](../Public%20edition.md) records which planning text was removed and gives the original checksums.
