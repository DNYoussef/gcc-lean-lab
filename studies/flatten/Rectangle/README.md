# The least relative error on four positive slope samples

List the four slopes by rows as A, B and C, D. Each is positive. Allow an arbitrary positive multiplier on each row and column, and choose one positive target. Relative error here is the largest absolute difference from that target, divided by the target.

**The smallest possible error has an exact formula.** Take the square root of the diagonal product divided by the off-diagonal product and call it r. The minimum error is the absolute difference between r and one, divided by their sum. Zero error is possible exactly when the two products agree.

Both products acquire the same multiplier. If every transformed entry is within a fraction e of a positive common target, each product lies between the squares of the lower and upper endpoints of that band. Cancelling the common multipliers gives both necessary inequalities for 0 <= e < 1:

```
A D (1-e)^2 <= B C (1+e)^2
B C (1-e)^2 <= A D (1+e)^2
```

The square-root formula follows by taking nonnegative square roots in both directions. One construction attains it. Choose row factors 1 and B r / D, and column factors r / A and 1 / B. The new diagonal values are both r, the two other values both one. Using the mean of r and one as the target gives precisely the claimed relative error for all four samples.

**M4 cannot be flat to five percent on the sampled rectangle.** Its slope is twice time minus the square of state. Use times 1 and 3/2 and states 1/2 and 1. The four values are 7/4, 1, 11/4 and 2. Their product ratio is 14/11, and the attainable four-sample error is approximately 6.021757 percent. These are field samples. Sharpness is for the four numbers and free positive row and column multipliers. It gives a necessary obstruction for a separate regular coordinate change whose derivative factors have these signs. It supplies no upper bound over the entire rectangle and no lower bound on endpoint error for a solver.

## Kernel replay

[Rectangle.lean](Rectangle.lean) exports `invariant`, `product_bounds`, `zero_impossible`, `lower_bound`, `balanced`, `sharp`, `m4_ratio`, and `m4_no_five_percent` in namespace `Rectangle`. The declarations `lower_bound` and `sharp` together characterize the minimum.

Run the following from this directory with an existing local package index and prebuilt mathlib. [verify.py](verify.py) pins Lean 4.28.0 and the mathlib revision, uses one Lean process and one thread, checks the reported axioms and requires a false five-percent fit to be rejected. It creates and removes its build directory locally.

```
python -I -B verify.py "path/to/packages.json" --lean "path/to/lean"
```

Replace both paths with local files. Use Python 3.10 or newer and Git. The JSON
index has a `packages` list with `name` and `dir` for each dependency. Use
absolute paths to local checkouts with prebuilt libraries in
`.lake/build/lib/lean`. Mathlib must be at revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Look for
`REJECTED_FALSE_M4_FIT` followed by `RECTANGLE_SHARP_OK`.

The [whole rectangle proof](../Balanced/README.md) controls additive error
in log slope across the rectangle under additional assumptions.
