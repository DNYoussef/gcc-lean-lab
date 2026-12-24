# Choose before the bill is known

Both bills use the same passing settings. Prices are natural numbers.
Each bill has a positive attained passing minimum. These minima are inputs
to the theorem. Separate evidence must establish them on an actual menu.

Multiply the first price by the second minimum and the second price by the
first minimum. Keep the larger product. Dividing this integer score by the
product of the minima gives the worse of the two price ratios. Subtracting
one gives the relative penalty without changing the order.

- threshold proves equivalence for every rational upper bound with
  nonnegative numerator and positive denominator. There is no rounding.
- minimax proves the same winners including ties. Best means meeting every
  such bound met by any passing setting. To compare with a rival, its own
  score over the common denominator suffices.
- attained gives existence even for infinite menus by descent on natural
  scores. This gives no finite search budget.
- floorScore, unitIff and commonIff show that every passing ratio maximum
  is at least one. The optimum is one exactly when a setting wins both bills.

## A unique compromise can lose on both bills

All three settings pass. The example in compromise uses work as price,
with size and error both zero for every setting.

| Setting | First price | Second price | Score | Worst ratio |
| --- | --- | --- | --- | --- |
| 0 | 2 | 8 | 16 | 2 |
| 1 | 3 | 6 | 12 | 1.5 |
| 2 | 4 | 4 | 16 | 2 |

Setting 1 uniquely minimizes the worst penalty at 50 percent. On the first
bill moving to 0 saves one work unit with equal size and error. Hence the
compromise fails the test that every move sacrifices something. These are
illustrative prices. No empirical endpoint or implementation is assumed.

## Replay

Run python -B check.py with Lean 4.28.0 and Python 3. An optional argument
selects a lean executable. The script checks Std alone, inspects seven axiom
reports and rejects a wrong cross multiplier and a strict comparison that
would even exclude a tie with oneself. Look for REGRET_OK.
