# When is a report enough to act?

Two positives can favor a conclusion even when repeating the first
test was the worse choice. Two people can agree on a route even when
neither can tell exactly what happened. Both examples start by naming
the decision. The first minimizes expected mistakes. The second requires
agreement in every allowed situation, including rare ones.

## Which test should come next?

In [EvidenceChoice.lean](EvidenceChoice.lean) the hidden class B occurs
one time in ten. The first test reports positive in four fifths of B
cases and one fifth of other cases. Pick one follow-up at no cost.

- A repeat copies the first answer with probability t. Otherwise it draws
  from the first test's distribution independently given the class.
  The copy probability is the same for both classes and first answers.
- A fresh alarm draws independently given the class. It reports positive
  in one fifth of B cases and never otherwise.

Count one mistake for guessing the wrong class. Use 250 units of joint
probability. The first positive contains 20 B units and 45 others.
The first negative contains 5 B units and 180 others. For a first
positive followed by a repeat, the four cells are

| Second answer | B | Other |
| --- | ---: | ---: |
| Positive | 16 + 4t | 9 + 36t |
| Negative | 4 - 4t | 36 - 36t |

For example, the first cell is 20 times the sum of t and four fifths
of the remaining fraction. Guess the larger class in each row. The
smaller count is the loss. A zero-mass row needs no posterior.

| First answer | Repeat loss | Fresh loss | Divide by for conditional risk |
| --- | ---: | ---: | ---: |
| Positive | smaller of 13 + 32t and 20 | 16 | 65 |
| Negative | 5 | 4 | 185 |

**Try t = 1/8.** Two positives give 16.5 B units against 13.5 others.
Choose B on seeing that pair. But before asking for the second answer,
the repeat would cost 17/65 in conditional error against 16/65 for the
fresh test. The best test changes at 3/32, while the class favored by
two positives changes at 7/32. Equality gives a tie at the respective
threshold. After a first negative, always use the fresh test.

The namespace is Connections.EvidenceChoice. For t = k/d with positive
integer d and 0 <= k <= d, the tables multiply all counts by d.
Theorem classMarginals checks the B and other counts separately for
both follow-ups on both branches. Theorem branchMass checks the totals.
Theorem attainable proves a deterministic rule realizes the row minima.
Theorems majority, costs, choice and separation check the switches
and worked example.
Theorem optimum evaluates the sum of the best branch counts. Divide
by `250*d` for overall risk. Lean starts from the four count tables.
The probability model motivating them is an assumption.

One agreeing pair cannot determine the chance of copying. If we always
repeat, theorem agreementCount gives `170*d + 80*k` matching units out
of `250*d`. Under the assumed rates the exact probability of agreement
is 0.68 + 0.32t, which does determine t. A sample frequency only
estimates that probability.

Andreas Krause and Carlos Guestrin,
[Near-optimal Nonmyopic Value of Information in Graphical Models](https://arxiv.org/pdf/1207.1394#page=3),
[Proceedings of the Twenty-First Conference on Uncertainty in Artificial Intelligence, 2005, pp. 324-331](https://arxiv.org/abs/1207.1394),
section 3.2, Example 1 and Proposition 2, PDF page 3,
study diminishing returns for information gain. Their sufficient
condition uses conditional independence given hidden variables. A
partially copied repeat here depends on the first answer even given
the class. In addition, the loss here counts mistakes. The two
thresholds above come from these tables.

## Can both people recommend the same exit?

In [JointExit.lean](JointExit.lean), two people each see their own
recommendation, A or B. They must propose the same allowed route by
a deadline. There is no second round. Suppose either reported route
is allowed. Can they agree by using their own report and their role?

**Follow AA, AB, BB.** Only A works in AA. The first person sees the
same report in AB, forcing A there too. The second sees the same
report in AB and BB. That forces A in BB, where only B works.
Each person acting alone could simply follow their own report.

Now give both a reliable public bit saying whether the reports differ.
On disagreement both choose A. Otherwise each follows their own
report. This works without role names. A person seeing A and a
disagreement still cannot tell AB from BA. If the only allowed route is
the one in the first person's report, that ambiguity matters. With roles
and the bit, both people can reconstruct the ordered reports.

The namespace is Connections.JointExit. A key contains everything a
person may use. Worlds sharing a possible key are linked. Theorem
component says that a unanimous rule exists exactly when each connected
class has an action allowed everywhere in it. It assumes a nonempty
action type so unused keys can have a default. Even worlds without
keys require some allowed action. Existence uses classical choice and
gives no execution cost or means of obtaining a trusted public bit.

Theorems eachAlone and chainFails check the obstruction. Theorem
namedRecovers proves reconstruction with roles and the disagreement bit.
Theorems namedIff, anonymousIff and rolesMatter identify the effect
of roles.
Theorem maximal shows that with hidden roles and own reports visible,
the disagreement bit suffices for every task solvable with a public
label unchanged by swapping the reports.
Theorem worksOfRecovery proves that recovering the world suffices
whenever each world permits an action. Theorem agreementWithoutRecovery
proves that this stronger information is unnecessary for the either-route
task. For that example one could choose B on disagreement just as well.

Robert J. Aumann, [Agreeing to Disagree](https://doi.org/10.1214/aos/1176343654),
The Annals of Statistics 4(6), 1976, pp. 1236-1239, defines common
knowledge using the finest common coarsening of information partitions.
See [pp. 1236-1237, PDF pages 2-3 including the cover](https://www.haverford.edu/sites/default/files/Aumann1976.pdf#page=2).
The meet appears on printed page 1237.

**Interpretive remark, outside the Lean proofs.** With one fixed key
per person in each world and the role visible, each person's equal-key
groups form a partition. Any common coarsening must keep each overlap
chain together, and the chain classes themselves give such a coarsening.
Anonymous keys can also link different people. Our question concerns
actions permitted across a class. It assumes no common prior or equality
of posterior beliefs.

## Check the proofs

Both modules import only Std. In this directory with Lean 4.28.0 run

    lean -j1 -DwarningAsError=true EvidenceChoice.lean
    lean -j1 -DwarningAsError=true JointExit.lean

Both commands should exit zero. The examples are mathematical models.
They establish neither the reliability of an actual measurement nor the
availability of an actual exit.
