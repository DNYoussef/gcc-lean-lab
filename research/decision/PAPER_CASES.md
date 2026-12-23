# A fragile test and a stronger comparison

A worked proposal for the Metascience Observatory. The question for a
reviewer is which inference would actually change. These retrospective
checks use published aggregates. They cannot establish what the authors
knew, whether anyone made a recording error, or whether an effect is real.

## Case 1. Infant choices

[Scarf, Imuta, Colombo and Hayne (2012)](https://doi.org/10.1371/journal.pone.0042698)
studied whether a salient bounce could account for infants' apparent
preferences between a helper and a hinderer. Their Results, Figure 1 and
Methods give the counts and directional tests. Their conclusion was that
simple association is a plausible alternative explanation.

**Reproduction.** The authors' one-sided binomial calculations check out.
Each row compares the indicated count to a fair binary choice, assuming
independent infants. Only the first probability column is the original
analysis. The last two columns show separate hypothetical changes.

| Condition and counted choice | Count | Published test, recomputed | One choice reversed | One supporting choice removed |
|---|---:|---:|---:|---:|
| Experiment 1, neutral over helper | 7 of 8 | 0.03516 | 0.14453 | 0.06250 |
| Top bounce, helper | 12 of 16 | 0.03841 | 0.10506 | 0.05923 |
| Bottom bounce, hinderer | 12 of 16 | 0.03841 | 0.10506 | 0.05923 |
| Both bounce, helper | 8 of 16 | 0.59819 | 0.77275 | 0.69638 |

The first three rows each cross the conventional 0.05 boundary with one
switch. The observed majority remains. A two-sided exact binomial test
gives 0.07681 for either 12 of 16 result. The authors specify directional
predictions, so choosing two sides after seeing the data would be a poor
basis for alleging an error. Eight of sixteen is an observed tie. The
95 percent exact binomial interval for the helper proportion spans about
25 to 75 percent. A claim of practical equivalence would need an
equivalence margin and more precision.

**A reviewer should also test the contrast the explanation predicts.**
The top and bottom conditions used separate groups. Count the helper
consistently. The result is 12 of 16 versus 4 of 16, a 50 percentage
point difference. A two-sided Fisher exact test gives 0.01211. This is
our post hoc, unadjusted comparison. We condition on the margins and sum
all table probabilities at most as large as the observed one, as in
[R's Fisher test](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/fisher.test.html).
All four possible directions for a single switch stay below 0.05.
Two switches can cross it. For example, 10 versus 4 gives 0.07317.
A blanket warning about the whole study would miss this distinction.

**What to request.** The Experiment 2 Methods list 15 exclusions across
the groups, including 11 incomplete sessions. Ask for condition-specific
counts and reasons, the original choice criteria and any blinded recoding
records. An additional opposing choice would turn 12 of 16 into 12 of
17 and give 0.07173. This is a hypothetical new observation. An incomplete
session need not contain a usable choice. Never recode exclusions as losses.

**What remains unidentified.** A difference between conditions cannot
isolate every cue that changed. [Hamlin (2015)](https://doi.org/10.3389/fpsyg.2014.01563)
subsequently tested the role of gaze and bouncing. A later
[multilab study by Lucca and colleagues](https://pubmed.ncbi.nlm.nih.gov/39600132/)
tested the broader helper preference in the hill paradigm. It did not
repeat this exact three-condition comparison. A useful new test would
vary gaze and bounce independently, with fixed choice and exclusion
rules. Review those existing experiments before commissioning more work.

## Case 2. A control against overflagging

[Mnih and colleagues (2015), Figure 3 and Extended Data Table 2](https://storage.googleapis.com/deepmind-media/dqn/DQNNaturePaper.pdf#page=11)
used a professional tester and random play as references for 49 Atari
games. They explicitly used 75 percent of the gap from random play to the
human score to describe comparable performance. We recover their count.

| Minimum share of the gap | Games meeting it |
|---|---:|
| 75 percent | 29 |
| 80 percent | 26 |
| 90 percent | 26 |
| 95 percent | 24 |
| 100 percent | 23 |

The majority holds through the median game, Fishing Derby, at about
93.5 percent. The 75 percent finding is resilient to substantial
tightening. A secondary summary saying the agent matched or exceeded
the tester in most games would be wrong. Keep the authors' qualifier.

[The transcription](atari.csv) contains displayed means and printed
percentages. Subtract random from agent and tester separately, then
divide the first difference by the second. Displayed means do not
reconstruct every printed decimal. Both columns classify the same games
at all five cutoffs. These are point scores under that protocol. We did
not rerun the agent or infer a population of human players. For broader
benchmark methods see [Agarwal and colleagues](https://arxiv.org/abs/2108.13264)
on performance profiles and uncertainty.

## Reproduce and interpret

Run `python -B paper_cases.py` and `python -B test_paper_cases.py` here.
No downloads or third-party packages are needed. [The script](paper_cases.py) contains the infant counts and reads the
game scores from [atari.csv](atari.csv). For the equal-tailed exact
interval in Case 1, use the Clopper-Pearson limits returned by
`binom.test(8, 16, conf.level=0.95)$conf.int` in R. For source comparison use the publisher's
[article XML](https://journals.plos.org/plosone/article/file?id=10.1371/journal.pone.0042698&type=manuscript)
and the table on PDF page 11. [ChoiceAudit.lean](../observer/ChoiceAudit.lean)
checks the integer inequalities and all immediate switches around the
direct comparison. It assumes the counts and the chosen test definitions.
It does not certify the transcription, Python or scientific interpretation.

The change-count idea follows [Walsh and colleagues](https://pubmed.ncbi.nlm.nih.gov/24508144/).
Here we specify the test, outcome and allowed changes separately. This
is not the clinical trial Fragility Index. Testing a contrast directly
follows the caution in [Gelman and Stern](https://sites.stat.columbia.edu/gelman/surveys/course/GelmanStern2006.pdf).
See [the methods review](OBSERVATORY.md) for the related multiverse,
specification curve, bounded-error and decision literature. The practical
addition is a reproducible record of the original claim, its smallest
tested counterexample, a surviving comparison and the missing evidence.
Neither the planner nor the physics model supplies these probabilities.
