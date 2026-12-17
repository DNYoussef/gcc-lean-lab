import Connections.HendrickxDeps.SupportBound

/-!
# HendrickxDeps (I17, plan item 1.3 leftover)

* `SupportBound`: in a two-round linear protocol whose rows read at most `a` values in round
  one and `b` in round two, each final value depends on at most `a * b` inputs; exact
  averaging of `N` real inputs therefore needs `N <= a * b`, and for `N = 240` this gives
  `a + b >= 31`.
-/
