import CrossMath.Response

/-!
# Bigeometric derivative and elasticity

For a positive power mixture, the CrossMath slope is the ordinary derivative of the
log of the mixture total with respect to log input (the elasticity), and its
exponential is the GK bigeometric derivative of the mixture.
-/

noncomputable section

namespace Connections

variable {iota : Type*} {s : Finset iota}

/-- The CrossMath slope is the log-log derivative of the mixture total. -/
theorem slope_hasDerivAt (hs : s.Nonempty) (c p : iota -> Real) (t : Real) :
    HasDerivAt (fun u => Real.log (CrossMath.Response.total s c p u))
      (CrossMath.Response.slope s c p t) t :=
  (CrossMath.Response.total_deriv c p s t).log (CrossMath.Response.total_pos c p hs t).ne'

/-- The GK bigeometric derivative of the mixture is the exponential of that slope. -/
theorem bigeometric_eq_exp_slope (hs : s.Nonempty) (c p : iota -> Real) (t : Real) :
    (GK.D GK.geometric GK.geometric (CrossMath.Dominance.mixture hs c p) (GK.geometric t)).val =
      Real.exp (CrossMath.Response.slope s c p t) := by
  rw [<- CrossMath.Response.decoded c p hs t, Real.exp_log (Subtype.property _)]

end Connections
