# What can incomplete observations determine?

Suppose an observer knows a hidden object is one of two candidates. How
many more bits does it take to identify the object? If the sender knows
the pair, one bit suffices. If the pair could be any two objects and
only the receiver knows it, the sender must be ready to name the object
in the entire population. With a million possible objects that takes
20 bits in the worst case.

The same distinction applies to classes of objects, predictions about
them and physical quantities. The proofs are in the namespace
`Observer.Recovery`. Import `InformationTheory` to use them together.

## Start with a question and a record

[GlobalRecovery](GlobalRecovery.lean) takes a relation saying which
records a world can produce and a function giving the desired answer.
A world may be compatible with many records, so noise and missing
measurements fit the same definition. The answer type is nonempty.
Decoders can take arbitrary values on impossible inputs.

- **No message.** A decoder exists exactly when all worlds compatible
  with any one record agree on the answer (`unique_iff`). Recovering
  a structure up to symmetry means choosing its symmetry class as the
  answer. Full reconstruction instead uses the identity function.
- **Both sides know the record.** Count distinct answers still possible
  at each record. A fixed number of bits suffices exactly when the
  available bit strings can label every such set (`shared_iff`).
  An infinite set at even one record rules out every finite budget.
  Empty records require no labels.
- **Only the receiver knows the record.** Join two worlds whenever
  they can give the same record but require different answers. A packet
  must assign different codes to joined worlds (`blind_iff`). This is
  graph coloring. In the opening example every pair is joined. The
  difference between the two budgets can grow without bound
  (`pair_shared`, `pair_blind`, `pair_cost`).

The sender knows the true world and can send any fixed-length, error-free
message. These are existence results using classical choice. They do not
promise a computable inference algorithm, a cheap sensor or an expected
compression rate. The graph criterion has clear precedent in
[zero-error coding with side information](https://arxiv.org/pdf/2211.03649#page=2).
That paper also studies asymptotic rates. Here the budget is for a single
record with a worst-case guarantee.

## Specify the available measurements

[ReportRecovery](ReportRecovery.lean) builds an actual record relation
from [Arrivals](Arrivals.lean). The erasure mask is shared and visible.
Each explanation may posit its own set of corrupted slots. For two
worlds with different answers, start with all scheduled slots before
erasures. Count those whose closed error intervals do not overlap.
Each absolute error radius must be nonnegative. Intervals that touch
at an endpoint still overlap.

A decoder works exactly when this count exceeds the number of allowed
erasures plus twice the per-world corruption allowance for every such
pair (`robust_iff`). With a separate packet sent without seeing the
record, only pairs assigned the same packet must clear this threshold
(`repair_iff`). This gives a test for a proposed measurement design,
without assuming that every possible question is measurable.

For [Fuller's two mirror positions](../fuller/FullerRevisit.md), the
readings are normalized squared distances to the anchors. Compare each
absolute gap in those readings with twice its error radius, also in
normalized squared distance units. If the count of strictly larger gaps
clears the threshold, no message is needed. Otherwise exactly one
reliable bit settles the choice (`mirror_cost`). That bit can name
the orientation. Error bounds on ordinary lengths require conversion.

## One exact expectation can carry more than any fixed bit budget

[PhysicalRecovery](PhysicalRecovery.lean) exhibits two continuous
ambiguities. The common mechanism is a whole family of different answers
compatible with the same record.

| Model | What the record misses | What resolves it |
|---|---|---|
| Two real two-level systems | The nine product expectations agree on every mixture of two specified states. A joint probability spans zero to one. | A joint expectation with nonzero contrast on the hidden matrix direction recovers the full normalized state together with those product expectations. |
| Conditional gravity model | Even all lightlike contractions leave the constant term free when a solution exists with fixed source and coupling. | One non-null contraction at a known site gives a decoder for the field of contractions and the constant under the assumed equation. |

The quantum example concerns real matrices. The product record uses three
local projectors on each side. It does not refute local tomography in
ordinary complex quantum theory. See [Hardy and Wootters](https://arxiv.org/abs/1005.4870).
The gravity theorem assumes the [solution law](Anchor.lean) in a fixed
frame. The free constant is the additive metric term, distinct from the
matter coupling. [Jacobson's physical argument](https://arxiv.org/abs/gr-qc/9504004)
involves additional hypotheses on horizons, heat and entropy.

## How many bits buy a given precision?

[PrecisionCost](PrecisionCost.lean) proves the sharp worst-case absolute
error when the target lies between zero and one and a single record
still permits that whole interval. Divide the interval equally among
all packet values and report the midpoint of each cell. The maximum
error is half a cell width. For a smaller error the equally spaced
endpoints would all need separate codes, one more than are available.
Even letting the sender see the record cannot improve this bound.

| Extra bits | Smallest guaranteed absolute error |
|---:|---:|
| 0 | 0.5 |
| 1 | 0.25 |
| 4 | 0.03125 |
| 6 | 0.0078125 |
| 8 | 0.001953125 |

The same bound applies to the hidden joint probability on the mixture
family (`mixture_cost`) and to the constant term **if externally
restricted to the unit interval** (`gravity_cost`). It is a scalar
guarantee. It says nothing about the number of trials needed to estimate
a probability, error in the entire matrix or the physical units of a
cosmological constant. The sender has exact knowledge before encoding.

The common result is a recovery and precision limit under specified
observations. It does not derive either physical theory from information
or establish scientific priority.
