# What does one shared fact save?

Twelve units are available. A, B and C may transfer payoff freely and must
divide the entire budget. Guarantee at least zero to A and B and two to C.
Each pair claims five units in every world. One member has a separate
claim of five, and the others claim zero. The unresolved fact is which
member has that claim.

| Worlds still possible | One payment to A, B, C |
| --- | --- |
| A or B | 5, 5, 2 |
| A or C | 5, 2, 5 |
| B or C | 2, 5, 5 |
| All three | Impossible at twelve |

Every pair of worlds admits a payment, but covering all three would
require paying every person at least five. Fifteen is enough. With the
single public answer to "Is it C?", twelve is enough. A no answer
requires at least five for A, five for B and two for C, so twelve is
also necessary. A yes answer allows 5, 2, 5 at that budget.

[blind](RobustAgreement.lean), [informed](RobustAgreement.lean) and
[pairs](RobustAgreement.lean) check the thresholds and pairwise claims.
The three units saved measure the change in the least sufficient budget
under this particular truthful report. They say nothing about the price
of learning it or anyone's willingness to disclose it.

## Calculating the reserve

Use a finite nonempty set of possible worlds. For each member take the
larger of their guaranteed floor and their largest individual claim.
For each pair take its largest joint claim. A single allocation must meet
all six resulting demands even when they arise in different worlds.

[needed](RobustAgreement.lean) takes the largest of five numbers.

1. The sum of the three individual demands.
2. A's demand plus the BC demand.
3. B's demand plus the AC demand.
4. C's demand plus the AB demand.
5. Half the sum of the three pair demands. Adding all pair payments
   counts each person's payment twice.

Every entry is a lower bound. For sufficiency,
[single](RobustAgreement.lean) uses the fixed-payment
[interval](SurvivalShare.lean#L42) test. At a budget meeting those
bounds, pay C the larger of C's individual demand and the combined AC
and BC demands minus the total budget. The interval test guarantees
that A and B can divide the remainder. [threshold](RobustAgreement.lean)
applies this construction to the six maxima. [reserve](RobustAgreement.lean)
gives the least nonnegative addition to any starting budget. Subtract
that budget from the five-number maximum and replace a negative result
by zero.

The six claims in every world and all three floors stay fixed as the
budget changes. Payoffs are divisible real amounts in one common unit.
A floor represents a payment guarantee. No behavioral or institutional
claim follows from calling it an agency floor.

## Earlier results and replay

The established [common_iff](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/agency/TripleCore.lean#L63-L65)
already tests one allocation against possibly infinitely many worlds.
[agreement_three](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/agency/TripleCore.lean#L120-L125)
handles linked observations. [commonAction](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/cooperation/Carse/Communication.lean#L125-L127)
explains why each public report needs one acceptable action. Here the
quantity of interest is the minimum budget before and after a specific
report. The proof imports only the sibling allocation result and Mathlib.

From the repository root with Lean 4.28.0 and the locked dependencies,
including Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365, run

    lake build Connections.SurvivalShare
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/RobustAgreement.lean
