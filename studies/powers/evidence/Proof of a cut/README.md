# What a retained witness protects

Cut.lean checks the logic. It does not check the equation, measured
endpoints, interval arithmetic, costs or a particular mask. Use the
separate Bounded regions checker for those recorded comparisons.

- preserve applies to any transitive better-than relation. Every excluded
  member of the original pool must have a retained better member of that
  pool. Any threat from a removed key is then also a threat from a survivor.
- pareto specializes this to smaller work, size and error. Dominance
  needs a strict improvement somewhere. The result compares membership
  for every key, so exact frontier ties survive individually. Natural
  ranks may represent exact error order on a finite menu. Preserve ties
  and include the threshold when assigning ranks.
- both covers a specific way to meet the premise twice. Keep work and
  size no higher and require the witness error, even after raising it to
  the credit floor, to be below the removed raw error. Apply pareto to
  each resulting certificate. Repeat for each bill. A strict resource
  improvement with no worse error can also use pareto directly.
- prices takes a separate eligible pool. Each removed eligible setting
  must have a strictly cheaper eligible survivor. If all removals fail
  the hard tolerance there is nothing to check for this condition.
  Flooring keeps valid failures in the comparison. A hard gate omits them.
- lostTies gives two passing keys of equal cost and resources. Raw errors
  zero and one become equal under a floor of one. Removing the second
  key loses both a floored frontier member and a cheapest-price tie.
  A strict raw error improvement alone therefore cannot protect either.

Run python -I -S -B check.py with Lean 4.28.0 installed. The script checks
five axiom reports and requires Lean to reject dropping the floor from
the error gap and permitting equal price. Expect CUT_OK.
