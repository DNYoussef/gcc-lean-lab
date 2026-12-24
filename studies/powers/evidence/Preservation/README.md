# When retaining every winner is enough

On a finite menu, filtering preserves the exact set of undominated settings
if and only if it keeps every originally undominated setting. Two settings
with the same winning scores count separately. Repeating the same setting
in a list does not create a new identity. Empty menus are allowed.

Preservation.above uses list induction. Whenever a setting has a better
rival, some original undominated setting is better than it. Transitivity
lets us compare through intermediate rivals. Irreflexivity prevents a
setting beating itself. Thus keeping every original winner supplies a
retained superior for each removal. Preservation.exactFilter then uses
Cut.preserve from the sibling folder Proof of a cut/Cut.lean.
The reverse implication follows from membership in the filtered pool.

Finiteness matters. If larger integers are better on all natural numbers,
there is no winner to keep. Keeping just zero creates a new winner.

## Apply the equivalence six times

- Use triples on the list of valid settings. For each of the literal and
  reduced bills, minimize work, size and error. Run once for raw error and
  once after raising all errors below one ppm to one ppm. Natural ranks
  must preserve order and exact ties in the chosen view.
- Use prices32 on the list of joint one-ppm passers only, once per bill.
  Minimize work plus 32 times size. With no passers that list stays empty.

For a common filter, preserving all six sets is equivalent to keeping
every member of their union. Count a key once in that union. This checks
the logic of a membership audit. It does not establish any input scores,
which charts should be kept, or performance on a different equation.

## Replay

Use Python 3 with Lean 4.28.0 installed. Run python -I -S -B check.py.
The checker reads the pinned Cut.lean from the layout above. If moved,
pass its path as the first argument. It builds the two modules serially
in a temporary folder. Expect PRESERVATION_OK after four axiom reports
and two rejected alterations. Keeping only one of two tied winners loses
the other identity. Looking at work alone can discard a price winner,
for example when work and size are (1,1) and (2,0).
