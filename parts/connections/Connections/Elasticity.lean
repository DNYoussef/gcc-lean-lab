import CrossMath.Response

/-!
# Bigeometric derivative and elasticity

For a positive power mixture, the CrossMath slope is the ordinary derivative of the
log of the mixture total with respect to log input (the elasticity), and its
exponential is the GK bigeometric derivative of the mixture.

What is proved, in plain words. The mixture is `f x = sum_i exp (c i + p i * log x)`, a
finite sum of positive power laws `exp (c i) * x ^ (p i)`, defined for `x > 0`. Write
`g t = log (f (exp t))` for the mixture seen in log-log coordinates, and let `slope t` be
the CrossMath quantity "weighted average of the exponents `p i`, each weighted by that
term's share of the total at `t`". Then (1) `g` has ordinary derivative `slope t` at every
real `t`, and (2) the GK derivative of `f` that uses the geometric scale (exp / log) on both
input and output equals `exp (slope t)` at the point `exp t`. The sum must be over a
nonempty finite set, so that the total is positive; positivity supplies the hypotheses of the derivative and
logarithm lemmas used.

Idea of the argument. (1) is the chain rule for `log`: the total is positive and
differentiable in `t`, so `log (total)` has derivative `total' / total`, which is the slope.
(2) is a rewrite: the CrossMath file `CrossMath.Response` already shows that the log of that
GK derivative is the slope, so exponentiating undoes the log.

Comparison with the published route. The log-log derivative `d log f / d log x` is the
standard definition of elasticity ([WikiElasticity2026]), and the bigeometric derivative is
known to equal `exp (x f' / f)`, the exponential of the elasticity ([BoruahHazarika2016a]).
That paper takes logarithms of the multiplicative
difference quotient `[f (h x) / f x] ^ (1 / ln h)` as `h` goes to 1, applies l'Hopital's rule
and exponentiates. We instead define the GK derivative through scale generators (a derivative
read in the coordinates `log x` and `log f`). The chain rule gives the mixture's elasticity,
and exponentiating the imported decoded identity gives its bigeometric derivative. The
finite-mixture weighted-average form is not taken from the cited sources. The mixture structure (that the
slope is a weighted average of exponents) comes from `CrossMath.Response`, not from this file.

References.

* [GrossmanKatz1972] Michael Grossman and Robert Katz, "Non-Newtonian Calculus", 2006 edition,
  ISBN 0912938013. Bigeometric derivative `exp (a f' / f)`, Sect. 4.3 (section read).
* [Grossman1983] Michael Grossman, "Bigeometric Calculus: A System with a Scale-Free
  Derivative", monograph, 1983, ISBN 0977117030 (section read).
* [BoruahHazarika2016a] Khirod Boruah and Bipan Hazarika, "Bigeometric Calculus and its
  applications", arXiv:1608.08088, 2016. Sect. 5.2 derives `exp (x f' / f)` as above and
  Sect. 6.1(v) writes `E = x y' / y` and calls `exp E` the resiliency.
* [WikiElasticity2026] Wikipedia contributors, "Elasticity of a function", Wikipedia, page
  read 2026-12-17 (no identifier). Lead section: point elasticity is `d log f / d log x`;
  on an interval, constant elasticity `a` means `f x = C x ^ a` there for some `C > 0`.
-/

noncomputable section

namespace Connections

variable {iota : Type*} {s : Finset iota}

/-- The CrossMath slope is the log-log derivative of the mixture total: for a nonempty
finite index set, `t -> log (total t)` has derivative `slope t` at every real `t`, where `t`
is already the logarithm of the original input. Here `total t` is the sum of the positive
terms `exp (c i + p i * t)`, so it is positive and its logarithm is differentiable. Each term
differentiates to itself times its exponent, so the derivative `total' / total` is the
weighted average of the exponents. -/
theorem slope_hasDerivAt (hs : s.Nonempty) (c p : iota -> Real) (t : Real) :
    HasDerivAt (fun u => Real.log (CrossMath.Response.total s c p u))
      (CrossMath.Response.slope s c p t) t :=
  (CrossMath.Response.total_deriv c p s t).log (CrossMath.Response.total_pos c p hs t).ne'

/-- The GK bigeometric derivative of the mixture is the exponential of that slope: the
derivative that uses the geometric scale on both input and output, taken at the point
`exp t`, equals `exp (slope t)`. This is the statement "bigeometric derivative = exp of
elasticity". It holds because the log of the left side is the slope (the CrossMath lemma
`decoded`), and `exp (log y) = y` for the positive value `y` on the left. -/
theorem bigeometric_eq_exp_slope (hs : s.Nonempty) (c p : iota -> Real) (t : Real) :
    (GK.D GK.geometric GK.geometric (CrossMath.Dominance.mixture hs c p) (GK.geometric t)).val =
      Real.exp (CrossMath.Response.slope s c p t) := by
  -- Replace the slope by the log of the GK derivative (lemma `decoded`), then cancel
  -- `exp (log y) = y`, which is valid because the GK derivative takes positive values.
  rw [<- CrossMath.Response.decoded c p hs t, Real.exp_log (Subtype.property _)]

end Connections
