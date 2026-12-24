# Knowing the minimum price

Assume fixed natural-number prices and a shared pass bit per key. Any unseen
bits can vary independently. The proposed minimum must be attained. If no key
passes there is no such minimum.

PriceValue.valueIff gives the exact test. Observe a failure at every strictly
cheaper key and observe at least one pass at the proposed price. To see why,
let all unseen keys pass. Any unseen cheaper key defeats the claim. Now let
all unseen keys fail. Only a recorded pass can witness the asserted price.
Conversely these observations survive every completion.

PriceValue.together applies the same test to each bill on the same observations.
PriceValue.hiddenTie has two passing keys priced at 7. Seeing just the first
certifies 7 even though the second could have failed. Either passing witness
can suffice, so there need not be a least set of observations by inclusion.
The sibling Proof/PriceEvidence.lean instead asks for every winner identity.
That requires resolving failures as well as passes at the tied price.
Neither claim here bounds search time, solver work or raw error.

Run python -B check.py with Python 3 and Lean 4.28.0 installed. An optional
argument selects a lean executable. The script uses Std, checks three axiom
reports, and expects Lean to reject requiring failures at the tied price
and allowing an unseen witness. Look for PRICE_VALUE_OK in the output.
