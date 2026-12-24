# Distinguishing two cost tables

Two models can assign different costs to a measurement plan while still
allowing the same noisy report. The endpoints matter. When two closed
error intervals just touch, the shared value leaves both explanations open.

[Recovery.lean](Recovery.lean) counts the diagonal transmissions that
separate two specified cost tables. Search for `resolves_iff` for the
exact threshold and `exact_surcharge` for its price in the stated local
protocol. It is a calculation for this pair of tables and this information
requirement.

The proof imports [Inverse.Hole](../../research/observer/Inverse/Hole.lean)
from the lab's ObserverResearch library. Use the [companion check](../README.md#reproduce-the-proof-checks)
to build both in order.
