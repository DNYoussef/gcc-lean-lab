# What would change a paper's conclusion?

A proposal for the Metascience Observatory, tested on our own claim.
No Observatory endorsement or integration is implied.

## Start with a decision a reviewer has to make

A paper says one method needs half as many observations as another.
Both percentage calculations check out. Does the recommendation survive
a different unit of analysis? Can the reviewer identify the records needed
to settle the question?

[The Observatory](https://metascienceobservatory.org/) already screens
papers for inconsistencies. [Dan Elton's account of scaling forensic
metascience](https://moreisdifferent.blog/p/scaling-forensic-metascience)
and the [Forensic Metascience AI Toolkit, The Metascience Observatory,
2026, version 1.100.0](https://github.com/The-Metascience-Observatory/forensic-metascience-ai-toolkit)
suggest a small addition after extraction. The toolkit already records
quotes, reproducible commands and adjudication decisions. We reviewed
the public description and README. We did not run their pipeline.

Give an adjudicator one reproducible comparison for a claim with
accessible counts. Keep the paper's analysis first. Separate a failed
reproduction from an alternative that answers a different question.
A policy-sensitive conclusion can be entirely legitimate. It should
never generate an automatic allegation or paper-level severity.

## Our example, including what breaks

Claim under review: Detailed transit geometry halves the readings needed
relative to sampling near the edge. **That wording overstates the evidence.**
The [frozen rule](MULTISTAR.md) selected a smaller budget on the early
events. Both methods passed on later events at 16 readings.

From this folder run `python -B claim_check.py` with Python 3.12 or later.
It uses the standard library, [star list](stars.csv) and [counts](curves.csv).
It emits the count file hash and exact-fraction decisions with decimal
scores. The [full replay](MULTISTAR_RESULTS.md) tests the underlying counts.
The new comparison is post hoc. Only the first row was the shared rule.

| Whose score counts? | Early geometry / edge at 16 | Selected geometry / edge | Later geometry / edge at 16 |
|---|---:|---:|---:|
| Equal stars, covered only | 95.009% / 94.400% | 16 / 32 | 95.567% / 95.229% |
| Equal covered transits | 96.522% / 95.902% | 16 / 16 | 96.809% / 96.673% |
| Equal stars, missed events score zero | 88.477% / 88.741% | neither | 87.569% / 87.140% |

The first row asks about the average star. The second gives stars with
more covered events more weight and pools coverage over attempts. The
third chooses a star uniformly, then an attempt uniformly within that
star. Misses earn zero. All use a 95 percent score target,
80 percent coverage and at least 30 covered transits per star per half.
Choose the smallest early budget on the tested grid from 2 through 64,
then check that choice on later data. The table's last column deliberately
holds the budget fixed. At the frozen choice of 32, edge scored 97.36
percent later. Neither method reached the third policy's early target.

A single directional success changed to a tie would lower the first
geometry score by at least 0.0104 percentage points, more than its
0.0090 point margin. The [test](test_audit.py) makes that change in
memory and the early choice becomes 32. No observed record was corrected
or shown to be wrong. This is a stress test of a threshold.

Dropping one star at a time and rerunning early selection preserves
the 16 versus 32 split only when omitting Kepler-5 b or Kepler-7 b.
Omitting Kepler-8 b gives 16 for both. The other five omissions give
32 for both. These overlapping subsets diagnose sensitivity to the
star list. They are neither independent replications nor estimates
of the probability of saving time.

The archive has 2,480 transits of eight stars. The injected one-minute
shifts are artificial. The two signs share flux, coverage requires both,
and a catalog derived from Kepler supplies the schedule. The 1,242 later
transits hold out event scores for budget selection only. A prospective
test would have to use information available at scheduling time, evaluate
one actual direction at a time and allow for dependence within stars.
These scores do not establish population reliability, an optimal design
or a telescope time saving. The [pilot](REPORT.md) also admits a perfect
zero-reading control on the common subset.

## Reproduction and limits of the math

From this directory, use the pilot and multi-star data directories
described in [the pilot](REPORT.md) and [the multi-star replay](MULTISTAR_RESULTS.md).
The diagnostic reads local data only. The oracle test uses seed 144.

    python test_audit.py
    python test_decide.py DecisionTest.test_oracle
    python diagnostics.py PILOT_DATA MULTISTAR_DATA

- The previous floating-point bin test could count a boundary sample
  twice. Shared bin edges fix the counterexample. Replaying the old match
  test found zero duplicate assignments within a direction across 1,103,216
  requested grid positions. This count includes the full grid before
  method selection, including 13,256 positions with empty timestamp
  windows. It is not a count of independent observations.
- The pilot previously chose the earliest member of an exactly flat fit.
  Rejecting nonunique peaks within a relative tolerance of one part in
  a trillion leaves the summaries unchanged. Of 397 accepted references,
  39 had a nonnegative shift within one percent of the winning fit score
  (improvement over the linear baseline). The closest gap was 0.376
  percent. This comparison measures fit sensitivity, not confidence.
- Both loaders now reject duplicate filenames and wrong manifest sizes.
  The multi-star loader checks distinct catalog IDs and result names.
  Replaying 1,610,208 pilot rows and 10,806,258 multi-star rows reproduced
  the pilot summary, multi-star trials, curves and budget choices.
- [The planner](decide.py) minimizes worst-case loss plus test costs
  over a supplied finite menu. The Kepler strategies are separate
  scheduling heuristics. We checked the planner's optimal worst-case
  totals against exhaustive branching on 512 small generated problems with integer centers and
  radii. [The formal development](../observer/Decision.lean) concerns the mathematical
  assumptions. It does not verify the Python, certify a paper's model,
  or turn a bounded error into a sampling probability.

## A blinded pilot worth doing

1. Pick one class of papers with group-level attempts, successes,
   exclusions and a stated decision threshold. Lock inclusion rules,
   plausible alternatives and success criteria before inspecting outcomes.
   Include unchanged controls, genuine discrepancies, legitimate changes
   of target and unavailable denominators.
2. Require two readers to locate the original quote, table cells, group
   and dependency IDs, units, exclusions and threshold. Preserve a source
   hash, extraction record and command. Abstain if counts or the population
   cannot be verified. Ask for the smallest missing table or clarification.
3. Randomize which reviews get the extra comparison. Have blinded experts
   independently judge whether each flag changes interpretation and
   resolve disagreements. Compare confirmed useful corrections per reviewer
   hour, false flags per paper, missed issues on controls, abstention rate
   and minutes per claim against the existing workflow. Report all eligible
   papers. Stop if the extra comparison adds work without improving yield.

For this example the first question for the author is whether the target
is a typical star or a typical transit. Another million flux rows cannot
choose the target for them. The script is specific to this example.
Testing the proposal on independent papers remains open.

## Where the methods come from

- [Steegen, Tuerlinckx, Gelman and Vanpaemel](https://doi.org/10.1177/1745691616658637)
  on multiverse analysis and [Simonsohn, Simmons and Nelson](https://doi.org/10.1038/s41562-020-0912-z)
  on specification curves motivate examining defensible choices. We did
  no specification-curve inference. [Kahan and colleagues](https://doi.org/10.1177/09622802241254197)
  explain how group and individual weighting change the target in cluster
  trials. The parallel here is the unit of averaging.
- [Walsh and colleagues](https://pubmed.ncbi.nlm.nih.gov/24508144/)
  count changes that overturn a significance decision. Our tie example
  changes a budget choice and does not calculate their Fragility Index.
  [El-Yaniv and Wiener](https://jmlr2020.csail.mit.edu/papers/volume11/el-yaniv10a/el-yaniv10a.pdf)
  develop the risk and coverage tradeoff for selective classification.
- [Walter and Piet-Lahanier](https://doi.org/10.1016/0378-4754(90)90002-Z)
  survey bounded-error feasible sets. [Bellman](https://pmc.ncbi.nlm.nih.gov/articles/PMC1063639/)
  supplies the dynamic programming principle. [Liu and Shachter](https://proceedings.mlr.press/r13/liu15a.html)
  study exact test sequencing with influence diagrams. Our planner
  uses adversarial outcomes and explicitly supplied losses.
- [Carter, Yee, Eastman, Gaudi and Winn](https://arxiv.org/abs/0805.0238)
  analyze transit timing precision. [Price and Rogers](https://arxiv.org/abs/1408.4124)
  treat finite integration time. These motivate attention to the slopes
  and cadence. Neither paper validates our schedule. See the two reports
  for the original ephemerides, catalog, MAST data and selection rules.
