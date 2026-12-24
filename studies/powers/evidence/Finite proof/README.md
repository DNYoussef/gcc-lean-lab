# When the eight-chart cut follows

ClockBlock.lean proves a conditional implication. The curvature estimate,
solver behavior, eligibility and prices are inputs. Lean does not derive
them from the differential equation or check any endpoint records.

A key is a chart and step count. Remove charts 86 through 89 and 96
through 99 at counts 1 through 128. Retain chart 01 at one step. The
valid pool can be any subset containing that witness. False selects the
literal bill, true the reduced bill. The cost assumptions in Evidence
are the nominal formulas for these settings only.

Use an exact common scale where one ppm is one million times a positive
integer unit. For example, clear denominators on a finite rational menu.
Preserve all error comparisons and equalities. Do not round raw errors.
Assume the witness error is at most 0.108745 ppm, each valid exclusion
has error at least 0.116024 ppm and each one-step exclusion at least
22 ppm. See General bound for the separate analytic argument and its
implementation assumptions.

- compareKey checks that the witness strictly improves raw error without
  more work or size. It passes one ppm. Either it saves work or the
  rival fails one ppm. At one step literal work and size tie.
- frontiers preserves each Pareto identity on either bill, including
  every exact tie. Set floor to false for raw error or true to raise
  errors below one ppm to the same level. Both retain valid failures.
- cheapest gates eligibility at one ppm, then compares work plus any
  nonnegative rational multiple of size. Every removed passer costs
  strictly more than the witness. All cheapest ties therefore survive,
  even when size has price zero.

Run python -I -S -B check.py with Lean 4.28.0 installed. Keep Proof of a
cut beside Finite proof or give the path to Cut.lean as the first
argument. The checker builds both modules in a fresh temporary directory,
checks three axiom reports and rejects two changes. The first permits
a one-step literal tie at one ppm. The second makes a reduced rival
cheaper in work. Expect CLOCK_BLOCK_OK.
