# What a size limit buys

A price per unit of formula size can miss the cheapest solution that fits a hard limit.
On B136, a cap of 13 admits a six-step solution costing 227 operations on the literal
bill. If you first keep only solutions that win at some positive price, the cheapest
one that fits costs 1,281 operations.

## Check the result

Use Python 3.10 or newer with the standard library. From this folder run

```
python -I -S -B verify.py
python -I -S -B "All steps lookup/lookup.py" B136 --cap 13
python -I -S -B "All steps lookup/lookup.py" B136
```

The first command should end with `CAPS_AND_PRICES_OK 256 tasks, 3616 cap rows, 287 gaps`.
The [lookup](All%20steps%20lookup/lookup.py) takes B001 through B256. Without a cap,
it minimizes work plus 32 times size. With a cap, it minimizes work over eligible
settings. Both modes retain ties.

## Two ways to choose

The archived study used explicit midpoint steps, 100 time and state chart pairs
per task and a one-part-per-million test in both implementations. The literal
bill charges the coordinate wrapper. The reduced bill charges a simplified
formula. Work counts modeled operations for one solve and excludes the search.
Size counts formula points. Compare settings within the same bill.

The first rule takes the least work that fits a given size cap. The second keeps
every setting minimizing work plus price times size for at least one positive
price, including all tied winners. It then applies the same cap and takes the
least work left. The gap is the extra work under the second rule.

| Bill | Cap rows | Rows with a gap | Tasks with a gap | Tasks losing a unique frontier choice |
| --- | ---: | ---: | ---: | ---: |
| Literal | 2,048 | 274 | 138 | 137 |
| Reduced | 1,568 | 13 | 13 | 13 |

Of 256 tasks, 141 have a gap under at least one bill and 10 under both.
Each row uses a different attainable size for a given task and bill. Intermediate
caps give the decision at the previous listed size. These frequencies depend on
this grid. The rows share equations and settings.

On B251 the literal bill has two settings tied at size 8 and work 973. Neither
wins at any price. Both disappear without losing a unique choice, yet the
cheapest remaining solution at cap 8 costs 1,487. This explains why the last
two literal counts differ. Including zero-price winners changes the tied sets
on 25 literal and eight reduced rows and leaves minimum work unchanged.

## Why the six-step choice loses at every price

On B136 the literal solution with square-root time and log state costs 227 at
size 13. A three-step solution costs 119 at size 14, so saving that one size
point must be worth at least 108. Against ordinary coordinates at size zero,
the six-step solution saves 1,054 operations. That requires a price no higher
than 1,054 divided by 13. No price meets both conditions. Dividing 1,281 by 227 gives
the work ratio. The sweep verifies this is the largest literal ratio in the table.
The [budget rows](Price%20cost%20portable/Budgets.csv) show all settings as
zero-based chart number followed by a slash and step count. The
[task summaries](Price%20cost%20portable/Tasks.csv) give one row per task and bill.

## What the replay verifies

[The runner](verify.py) checks the original file hashes and recomputes all
1,539 price intervals from the [work and size frontier](Size%20replay/All%20size%20limits/Completing%20size%20Frontiers.csv).
It checks the [missed choices](Size%20replay/All%20size%20limits/Price%20coverage.csv).
[The cost calculation](Price%20cost%20portable/cost.py) uses the intervals and
[cap ties](Size%20replay/All%20size%20limits/Cap%20ties.csv) to reconstruct the
two output tables. [The independent sweep](Price%20cost%20portable/verify.py)
uses the [settings](All%20steps%20lookup/Settings.csv) and [price-32 choices](All%20steps%20lookup/Choices.csv)
to compute bills, attainable sizes, price crossings and ties. The
[lookup tests](All%20steps%20lookup/test_lookup.py) also exercise damaged rows.

This compact replay starts from the saved qualifying settings. It does not run
the solver, retest the tolerance, or prove that no excluded chart or step count
could improve the archive. Those checks need the original numerical records.
The results describe this finite menu and these cost rules.
