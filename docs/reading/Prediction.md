# When can you forget the past?

Two records end in ABAB. In one, the next letter must be A. In the
other, its chance is one half. Even a much longer shared ending can
hide that difference. Yet one extra bit about time fixes this example.

## Read the last letter, with and without a clock

Start in state 1. Each row lists the possible next letters, their
probabilities and where the process moves. This is the
[three-state example](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/predictive-memory/finite-memory-certificate.md?plain=1#L12).

| State | A | B |
| --- | --- | --- |
| 1 | Certain, go to 2 | Impossible |
| 2 | Half, go to 3 | Half, go to 1 |
| 3 | Impossible | Certain, go to 2 |

A window suffices here if every two possible histories ending in the
same window give the same probabilities for **every future sequence**.
For this test the predictor receives only the window, without its
position in the stream. Compare two histories of possibly different
lengths, each at least as long as the window.

- AA always ends in 3 and BB always ends in 1 when possible. Testing
  just repeated letters makes a two-letter window look promising.
- AB returns state 1 to 1 and state 2 to 2, each with probability
  one half. Start with either an empty history or one A. Append any
  positive number of AB pairs to both. The endings match, but the
  final states are 1 and 2. Even their next-letter probabilities
  disagree. This defeats every fixed window, however rare the histories.
- **Give the predictor the step count modulo two.** At odd times it
  must be in state 2. At positive even times A just led to 3 and B
  just led to 1. The initial state is given. The last letter and this
  bit recover the state, hence all future probabilities. With only
  the bit, AA and AB at time two are still ambiguous.

The time distinction is a deduction from the table. The two histories
in the failure test differ in length. They cannot refute a predictor
that knows the time. Nor does a long window imply a large storage need.
One can just update the current state as each letter arrives.

### What the proposed stopping test measures

The [memory note](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/predictive-memory/finite-memory-certificate.md?plain=1#L4-L10)
assumes a minimal finite-dimensional linear representation. Every
direction is reached by combinations of history records, and future
observations distinguish the directions. Two positive-mass records
then predict alike exactly when their rows are proportional. A zero
row represents an impossible history and gives no conditional forecast.

The second exterior power records whether pairs of directions still
span area. Start with all such directions and repeatedly span the
images under **all** letter maps. Zero means every ending of that
length erases the distinction. An unchanged nonzero space stays
unchanged on the next update. With dimension d there are only d
choose two dimensions to lose. This is a proposed general certificate,
not an inference from testing a handful of words.

A nearby Lean result, [Fuller.Belief.capacity](../../research/fuller/Belief.lean#L7-L21),
counts how many distinct labels fit in a fixed number of bits. That
question does not require the bits to be the most recent letters.

## Four readings can settle an exact model and still mislead with noise

The [moment note](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/moment-prediction/horizon-and-neutral-gap.md?plain=1#L4-L14)
asks a different question. A reading at order k adds positive weights,
each multiplied by its own decay factor raised to k. Factors lie from
zero to one. The reference has weight 125/16 at one and 2025/16 at
one third. These are weighted sums, not letter probabilities.

For exact readings at orders zero through three, evaluate the cubic
`(1-x)(x-1/3)^2` with those same weights. Its weighted sum is fixed by
the four readings and is zero for the reference. Every contribution
is nonnegative. So each positive-weight factor must be one or one
third. The first two readings then fix the total weight at each.
This gives every later reading under these assumptions.

Now move just one unit of weight from one to a factor just below one.
For a horizon of H steps choose the factor one minus one over H.
The largest absolute discrepancy in the four readings is at most
three divided by H. Each of the first three multiplications loses at most
one over H. At order H the discrepancy exceeds one half. To see why,
raise the reciprocal factor to H. Expanding gives at least one plus
the ratio of H to its predecessor, already more than two for H above one.
Increasing H from 12 to 1200 shrinks the early bound from one quarter
to one four-hundredth without removing the large later difference.
The distance between the moved factor and one shrinks to 1/H.
This example does not refute a bound that keeps the gap fixed.

[Observations.Moments.two_terms](../../parts/crossmath/Observations/Moments.lean#L182-L187)
gives the reference mixture. [lower](../../parts/crossmath/Observations/Moments.lean#L145-L148)
and [attained](../../parts/crossmath/Observations/Moments.lean#L173-L177)
address **five** readings and **relative** error in a separate fit.
They do not establish the four-reading absolute-error horizon estimate.
This companion includes no build log or axiom report for Belief.lean
or Moments.lean.

Both research packets label their general statements as targets. See the
[memory status](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/predictive-memory/predictive-memory-review.md?plain=1#L3-L13)
and [moment status](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/moment-prediction/moment-prediction-review.md?plain=1#L3-L13).
Neither current note carries an approval. The memory review ran into
a quota limit. The moment text changed after its historical approval.

## Try the counterchecks

Run this block with Python 3 and assertions enabled. It uses fractions
and no packages. The negative control substitutes AB for the apparently
decisive AA and BB tests. For one through twelve AB pairs the code
checks the probability of each history and the conditional chance of A.
The return-to-state argument above covers arbitrary window lengths.

```python
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

moves = {(1, "A"): (2, F(1)), (2, "A"): (3, F(1, 2)),
         (2, "B"): (1, F(1, 2)), (3, "B"): (2, F(1))}

def trace(word):
    state, mass = 1, F(1)
    for letter in word:
        state, weight = moves.get((state, letter), (None, 0))
        if not weight:
            return None, F(0)
        mass *= weight
    return state, mass

def end(word):
    return trace(word)[0]

def targets(suffix):
    return {end(prefix + suffix) for prefix in ("", "A", "AA")} - {None}

assert targets("AA") == {3} and targets("BB") == {1}
assert targets("AB") == {1, 2}
for n in range(1, 13):
    u, v = "AB"*n, "A" + "AB"*n
    mass = F(1, 2**n)
    assert trace(u) == (1, mass) and trace(v) == (2, mass)
    assert trace(u + "A")[1] / mass == 1
    assert trace(v + "A")[1] / mass == F(1, 2)
    for word in product("AB", repeat=n):
        if end(word) is not None:
            assert end(word) == (2 if n % 2 else 3 if word[-1] == "A" else 1)
print("SUFFIX_ONLY_REJECTED")

for H in (12, 1200):
    factor = 1 - F(1, H)
    assert max(1 - factor**k for k in range(4)) <= F(3, H)
    assert 1 - factor**H > F(1, 2)
print("HORIZON_CHECKED")
```
