# What can agreement hide?

Averages can conceal variation. Reports that agree on every overlap
can still describe an impossible world. Even a possible report can
leave the underlying world ambiguous.

Both studies give written arguments with Lean targets. The
[partition text](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/partition-resistance/partition-resistance-review.md?plain=1#L3-L13)
matches the packet that one automated review approved as a written
argument only. The record does not verify the reviewer model identity. The
[patch text](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/patch-information/patch-information-review.md?plain=1#L3-L13)
has changed since review. The linked Lean results address related
questions. This companion includes no build log or axiom report for
the linked Lean files.

## What survives averaging?

The [partition study, lines 4-14](../../research/partition-resistance/visible-entropy-bound.md)
uses a finite connected conductance network with at least two nonempty
blocks. Give every vertex positive probability. Replace each positive
density by its conditional mean in its block. Visible entropy applies
the following expression to the resulting values, using natural logs.

    mean(v log v) - mean(v) log(mean(v))

Subtracting this from full entropy gives the weighted sum of within-block
entropies.

Here is an example added for this guide. On a three-vertex path
with equal probabilities, group the
first two vertices. Values 1, 3, 2 become 2, 2, 2. Visible entropy
vanishes but full entropy is log(27/16)/3. With unit conductances,
production is twice log 3 plus log(3/2), also positive. Halving all
densities gives mean one and halves both entropy and production.

Write R for the largest effective resistance between two vertices
in different blocks.
The proposed bound is eight times visible entropy at most R times
production, counting each edge once. Sample one representative per
block according to its conditional law. Jensen bounds visible entropy
by the expected entropy of these vectors. Convexity bounds each vector
by a corner of the box between its smallest and largest values. When
distinct, these extremes occur in different blocks. This is why the
cross-block resistance suffices.

At a corner with values s squared and t squared, t >= s > 0, assign
mass p to the upper value, with 0 < p < 1. Differentiating the entropy
twice with respect to t gives

    2 p log(u/p) + 4 p (1-u),  where u = p t^2 / ((1-p)s^2 + p t^2).

The derivative of this expression in u is 2p/u - 4p. The maximum of the second derivative
on p <= u < 1 is therefore at the larger of p and one half. The
maximum second derivative C(p) is at most one, equal to one only at
half mass. Integrating twice from t=s gives C(p)/2 times the squared
difference of the square roots as an upper bound. Apply the resistance
inequality to those roots and sum the edge inequality

    4 (sqrt(a)-sqrt(b))^2 <= (a-b)(log(a)-log(b)).

For block masses 1/4 and 3/4 the two values of C are (1+log 2)/2 and
3/4. The larger is strictly below one. This improves the bound without
identifying the best fixed-mass constant. Sharpness of eight allows
the probability to vary. For densities (1+epsilon h) squared, production
and visible entropy divided by epsilon squared tend respectively to
four times the energy of h and twice the variance of its block means.
Take a resistance extremizer h and then concentrate probability equally
on a maximizing pair in the limit. The variance tends to one quarter
of the squared difference on that pair, giving the claimed factor.

Compare [sharp_entropy](../../parts/discovery/Discovery/Uniform.lean#L184-L191)
and [positive_infimum](../../parts/discovery/Discovery/SharpRate.lean#L347-L351).
These concern full entropy and unrestricted vertex pairs. Bounding
visible entropy by full entropy in those theorems gives only the
all-pairs diameter. The cross-block bound needs the extra argument.

## What survives agreement?

The [patch study, lines 5-17](../../research/patch-information/conditional-information-on-trees.md)
assumes a uniform latent vector over a finite field and linear readings.
Every repeated index means the same probe. L contains tuples of locally
possible reports agreeing on repeated entries. G contains tuples
produced by one world. The defect in bits is log base two of |L|/|G|.
It measures excess combinations. It does not count worlds per report.

Project both sets onto all shared entries. Count the excess there,
then compare the numbers of ways to complete a shared tuple. In L
each report can be filled independently given its own incident entries.
In G the completions must occur together. Linear maps have constant
fiber size over their images. Even an impossible shared tuple in L
has locally realizable incident parts. No global probability needs to
be conditioned on that impossible tuple.

Taking logarithms, the completion gap splits into what other shared
entries reveal about each report beyond its own incident entries,
and the dependence left among reports given all shared entries.
For a tree where each probe occurs in a connected subtree, the parent
contains every entry shared with earlier reports in parent-first order.
The defect then sums the information each new report shares with the
earlier ones beyond its overlap with its parent.

Take independent uniform bits x and y. Let z be their sum modulo two.
The second example is the study's negative test. The first and third
are additions for this guide.

- Reports (x,y) and (y,z) allow eight matching triples but only four
  occur. Given y, either x or z determines the other. This accounts for
  one bit. The joint reading identifies each of the four worlds.
- Add (z,x). All entries are shared. The counts remain eight and four,
  but the entire bit is now in the shared projection. Omitting that
  term gives zero. Every pair of reports would have to be adjacent in
  a valid tree. Three edges on three vertices form a cycle.
- Instead let x, y and z vary independently and add an unobserved bit.
  All eight triples occur, each in two worlds. The defect is zero even
  though exact world recovery fails.

In a conversation, matching details still leave a reason to check the
whole story against its constraints. Choosing an action adds a further
question. Can each person compute the same acceptable answer from what
they see? [commonPolicy](../../parts/connections/Connections/CollectiveObservation.lean#L81-L88)
asks this for two specified observers. The counts alone establish
neither a communication cost nor a model of human belief.

## Replay with Python 3

Keep assertions enabled. For the two triples of mean two, exponentiate
three times the entropy to compare rationals exactly. The replay checks
the block means, both entropy examples, the exponential of production
and the finite counts. The general inequalities remain paper arguments.

~~~python
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def check_entropy(a,b,c):
    assert a+b+c == 6
    return F(a**a * b**b * c**c, 2**6)

assert check_entropy(1,3,2) == F(27,16) > 1
a,b,c = 1,3,2
mean = F(a+b,2)
assert (mean,mean,c) == (2,2,2) and check_entropy(2,2,2) == 1
assert F(b,a)**(b-a) * F(b,c)**(b-c) == F(27,2)
bits = (0,1)
G = {(x,y,(x+y)%2) for x,y in product(bits, repeat=2)}

def compatible(patches):
    def project(row, patch):
        return tuple(row[i] for i in patch)
    allowed = [{project(row,p) for row in G} for p in patches]
    return {row for row in product(bits,repeat=3)
            if all(project(row,p) in a for p,a in zip(patches,allowed))}

tree = compatible([(0,1),(1,2)])
cycle = compatible([(0,1),(1,2),(2,0)])
assert tree == cycle and len(tree) == 8 and len(G) == 4
assert (0,0,1) in cycle - G
assert {r[1] for r in G} == {r[1] for r in tree}
worlds = list(product(bits,repeat=4))
assert {r[:3] for r in worlds} == cycle and len(worlds) == 2*len(cycle)
assert all(sum(r[:3] == t for r in worlds) == 2 for t in cycle)
print("INFORMATION_EXAMPLES_OK")
~~~
