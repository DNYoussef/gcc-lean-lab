# Which evaluations can an exact search avoid?

An ordered scan can find the entire passing Pareto frontier with the
fewest calls on each realized table among observation lists that certify
the answer on every consistent completion. Work and formula size are known for every
key. A call reveals one key's validity and error. Any combination of
hidden results is allowed. We want every winning identity, even when
several have exactly the same scores.

## Try the rule

First discard invalid rows and errors above the limit when computing
the frontier. Among passing rows, count every error at or below the
floor as equal to the floor. The floor cannot exceed the limit.
Smaller work, size and scored error are better. To dominate another
row, a row must improve at least one score without worsening any.

1. Visit every key by increasing work, breaking ties by increasing
   node count. Break remaining ties by key or in any order.
2. Skip a fresh key only if an evaluated valid row has reached the
   error floor and uses no more of either resource, with strictly less
   of at least one. Otherwise call the evaluator. Reuse repeated keys.
3. Compute the passing frontier of the evaluated rows. Some evaluated
   rows can still fail or turn out to be dominated.

Take a floor of one and a limit of ten. The letters are different keys.
[FourKeys.paidAndReturned](OrderedSearch.lean#L273-L290) checks the paid
and returned identities, taking D's hidden error to be zero.

| Key | Work | Nodes | What happens |
| --- | ---: | ---: | --- |
| A | 4 | 3 | Pay. Valid, error one. |
| B | 4 | 3 | Pay. Valid, error zero. Ties A after flooring. |
| C | 5 | 2 | Pay. Invalid. A and B both need more nodes. |
| D | 5 | 3 | Skip. A already beats D's best possible triple. |

A and B are both returned. C cannot be skipped just because it actually
fails. Its hidden result could instead have been valid at the floor.
D could also be valid there, but its higher work would still lose.

## Why an adaptive search cannot save a call here

Imagine an auditor with the whole table. Mark a key as required if
**no valid row anywhere** reaches the floor and strictly improves its
resource pair. This offline description does not tell the scan hidden
values.

- Any such improving row precedes the key in the scan. If that row
  was skipped, its own paid witness also improves the key by transitivity.
  So the scan pays exactly the required keys. See
  [orderedScan](OrderedSearch.lean#L103) and [exactKeys](OrderedSearch.lean#L159).
- Leave a required key unobserved. Make all unseen rows invalid. Then
  change only that key to valid with zero error. No observed row can
  dominate it, so the two answers differ. Equal resource pairs cannot
  block it. This uses [criterion](Forecast.lean#L45) and
  [inferred](OrderedSearch.lean#L125), even if a proposed answer is
  allowed to name unseen keys.
- A deterministic adaptive rule using just the past answers follows
  the same transcript on any completion agreeing on every queried key.
  If always correct, its final answer must work on every such completion.
  [minimum](OrderedSearch.lean#L165) therefore forces inclusion of
  every required key. The Lean statement is about the resulting
  certificate. This transcript argument explains its adaptive use.

[Certificate.ofSafe](OrderedSearch.lean#L235-L247) proves the converse
for the paid set. Its measured frontier is one fixed answer on all
consistent completions. [Certificate.attained](OrderedSearch.lean#L250-L255)
applies this to the scan itself, so the scan qualifies for the comparison.
[shortest](OrderedSearch.lean#L221) counts calls, including repeats.
[cheapest](OrderedSearch.lean#L194) allows any fixed nonnegative integer
charge per key. The empty
menu needs no calls. If no row reaches the floor, every key is required,
even when no row passes. The guarantee does not promise savings.

## Related work

Papadias, Tao, Fu and Seeger, [An Optimal and Progressive Algorithm for Skyline Queries](https://doi.org/10.1145/872757.872814)
(SIGMOD 2003, pp. 467-478, [author's copy, section 3.3](https://cse.hkust.edu.hk/faculty/dimitris/PAPERS/SIGMOD03-Skyline.pdf#page=7),
Lemmas 4-5 and the following theorem),
bound the index reads needed for a skyline using optimistic corners.
Here each read reveals one key's validity and error. We require every
passing frontier identity, including ties. Erlebach et al.,
[Computing Minimum Spanning Trees with Uncertainty](https://drops.dagstuhl.de/storage/00lipics/lipics-vol001-stacs2008/LIPIcs.STACS.2008.1358/LIPIcs.STACS.2008.1358.pdf)
(STACS 2008, sections 2 and 2.1, Theorem 2.2), use sets that every
verification must query at least once in a general strategy applied
to uncertain spanning trees. Here each required key is compulsory
on its own.

## Limits and replay

The key type is the whole menu. The list must cover it. The model uses
exact ordered natural levels, including ties. The Lean scan uses
classical predicates and does not certify a particular executable.

Three extensions are prose arguments outside the Lean replay.

- The same scan and minimum apply to finite ordered scales. Rank all
  admissible levels, including zero, floor and limit for nonnegative
  errors. Keeping ties preserves every comparison in `Eligible`, `Beats`
  and `Witness`. For the lower bound, only two completions are needed.
  Make all unseen keys invalid, then let one required unseen key be
  valid at zero error. Both must be allowed. This argument needs no
  interpretation of natural numbers above the highest rank.
- [observable](OrderedSearch.lean#L17) covers one decision. By induction
  over the scan, agreement on its paid keys gives the same decisions
  because the previously paid keys and their results agree at each step.
- For fixed nonnegative real charges, the scan has no repeats and every
  certificate includes its keys. Extra calls can only add cost.

There are no free observations, restrictions linking errors or validity
between keys, or extra information from solver structure. Independence
means freedom to complete the table, not a probability assumption.
The result does not compare wall time, search overhead, parallel work,
bounded-error randomized rules, heuristic success or finding just one
acceptable or balanced answer.

Use the GitHub repository `DNYoussef/gcc-lean-lab` at baseline
`0fb65bdbde02208462e8d34e45486349384f00d9` with Lean 4.28.0.
Copy the supplied OrderedSearch.lean and OrderedSearch.md into
`parts/connections/Connections/` beside the existing Forecast.lean.
This is the layout for the relative links above. Check the SHA256
digests of the two Lean files using LF line endings.

    Forecast.lean       19288d1eeb0e5463e3f800b1b95967ae011285c1efd8f415f16234c120c51a6e
    OrderedSearch.lean  358da4f324c16d1497a374b1bbcd2f0e9dc2e1fe2a41c0a41d2ce7c7ea999aff

From the repository root containing lakefile.toml, run

    lake build Connections.Forecast
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/OrderedSearch.lean
