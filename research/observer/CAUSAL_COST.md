# What it costs to tell every observer

The [free writing example](CROSS_REVIEW.md) put copies of a bit on two
unit edges ten units apart. That costs two if the writer can place
correlated copies anywhere. What if only one corner knows the bit?

## A ten by one rectangle

Measure distance in units that a signal travels in one unit of time.
Each bit sent to one recipient costs the length of that link. Take
Euclidean lengths and allow parallel transmissions, immediate forwarding
and no other channel for the answer. Start at the lower left.

| Available sites and rule | Cost per bit | Last arrival in this schedule |
| --- | ---: | ---: |
| Free coordinated storage on the two short edges | 2 | No delivery model |
| Four corners, forward from the lower right | 12 | 11 |
| Add two interior relays | About 11.732 | About 10.577 |
| Send straight to every other corner | About 21.050 | About 10.050 |

**The deadline changes the cheapest route.** With only the corners,
a deadline below the diagonal length (square root of 101) is impossible
for even one unknown bit. From the diagonal length up to but excluding
11, every detour via a different corner is too long for every recipient.
Each must get the full information directly. The cost is 11 plus the
diagonal length. At 11 the source can send up the left edge and across
the bottom at once, and the lower right corner can forward up the right
edge. The minimum drops to 12. This comparison assumes that sending
more bits in parallel does not add latency.

With arbitrary additional relay positions the proved lower bound is
11 per bit. Put two relays on the horizontal midline, each inset from
its nearest vertical side by the square root of three divided by six.
Send to the left relay, branch to the upper left and right relay, then
branch to both right corners. The four short links each have length
one over the square root of three. The total is ten plus the square root
of three. This gives an upper bound. We have not proved its optimality
over arbitrary coded protocols and placements.

## What is checked in Lean

[CausalCost.lean](CausalCost.lean) works with a fixed finite list of
single-bit deliveries. Every message is a function of the answer.
Locality means that two inputs giving a sender the same earlier inbox
must give the same outgoing bit, except at the source. This permits
feedback, compression and nonlinear processing. The order, endpoints
and clock readings are independent of the answer.

Fix a shared preliminary record as in [GlobalRecovery](GlobalRecovery.lean).
If it leaves at least two to the power n distinct answers, choose that
many representative worlds and label them by n-bit strings. Any exact
decoder for all worlds must distinguish this restricted family. The
file starts at the labelled family. Passing to representatives is the
application argument. The converse for one known packet is literal
copying. No distribution on answers is assumed.

* `cut` counts bits entering any region that contains a reader and
  excludes the source. Identical incoming transcripts give identical
  local records by induction on delivery order. Counting possible
  transcripts forces at least n incoming bits.
* `projection` integrates these counts over thresholds of any real
  coordinate. Each message contributes its projected length. A cut
  between two readers always has a reader opposite the source.
* `distance_floor` and `distance_attained` show that the least cost
  of delivering one unknown bit to one other site equals their
  distance when a direct link is available. Thus calibrated optimal
  pair costs recover the metric used for transmission. The metric
  enters through the link prices. No spacetime dynamics follow.
* `diagonals` combines the sum and difference of two coordinates.
  The average of the absolute changes in these projections equals
  the larger coordinate displacement. Each link costs at least that
  much. Applying the two projections to opposite pairs of corners
  gives `rectangle`, the half-perimeter floor even with relays.
* `four_sites` and `attained` give matching bounds for the corner-only
  case. For each bit, charge a short side to each nonsource corner
  and the excess width over height to a left-to-right crossing.
  The link prices cover these charges even if a link does both jobs.
  The schedule copies an arbitrary length packet over three sides.
* `relay_valid` and `relay_cost` check the one-bit six-site construction
  and its exact Euclidean cost. Repeating a one-bit schedule works for
  a packet. The geometric comparison uses the usual Euclidean distance
  properties when applying the abstract cost assumptions.
* `timed_local`, `deadline` and `urgent` check the timing logic. A relay
  may use only earlier messages that have arrived. The signal speed
  bound is an assumption. If the deadline is strictly earlier than
  every detour, the direct incoming messages must themselves contain
  at least n bits. The numerical deadline comparison above applies
  these theorems to the three recipients and sums disjoint messages.
  Arrival times and that case analysis are tested separately in Python.

## Independent checks and limits

[The Python check](check_causal_cost.py) searches informed subsets for
one bit and enumerates first deliveries for the timed four-site example.
With only two inputs, any message is constant or distinguishes them.
The first distinguishing delivery to each site must come from an
already informed site. Retaining one such parent per site and forwarding
immediately cannot increase cost or arrival time. This reduction does
not justify a search over trees for arbitrary block codes. The numerical
comparisons use floating point. Lean checks the exact relay cost and
the general timing inequalities. The numerical deadline curve is an
application of those inequalities, with a separate one-bit search.

From the repository root, run

    lake build Research Discovery
    lake env lean -DwarningAsError=true research/Audit.lean
    lake env lean -DwarningAsError=true parts/discovery/Audit.lean
    python research/observer/check_causal_cost.py

This analysis does not price broadcast, pre-positioned correlated
information, errors, input-dependent timing, finite bandwidth, hardware
energy or quantum channels. Cost is measured in bit-distance, not joules.
The rectangle is a classical communication result. A tensor restriction
is a different operation.

## Related work

[Grover](https://arxiv.org/abs/1401.1059) studies bit-meters and energy
models. [Ye and colleagues](https://arxiv.org/abs/1407.3566) compare
geometric routing and network coding. The relay construction uses the
classical [Steiner tree geometry](https://mathweb.ucsd.edu/~ronspubs/76_10_steiner_trees.pdf).
The [arithmetic tensor geometry introduction](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)
motivated the half-perimeter question. These proofs were developed for
the local observation library. We have not audited the external proof
collection or established priority.

[The planar extension](SPATIAL.md) integrates projected widths over
all directions and compares classical, assisted and electrical
constraints. The gap between the lower bound and the cheapest
achievable coded schedule remains open in this library.
