import Discovery
import Lean.Util.CollectAxioms

/-! Axiom audit for the Discovery library. Run with
`lake env lean parts/discovery/Audit.lean`. It fails when:
- a Discovery module (`Discovery` or `Discovery.*`) declares an axiom;
- a Discovery module holds no theorems;
- a listed theorem below is missing, is not a theorem, or is not defined in a
  Discovery module;
- any declaration of a Discovery module, private and compiler-generated ones
  included, depends on an axiom other than propext, Classical.choice and
  Quot.sound.
Selection is by defining module, not by name, so a declaration placed in
namespace Discovery by another module is not audited here, and a Discovery
declaration in another namespace is. The listed names are the public
theorems of the two original Lean 4.19 audits (74 + 102); the list, not a
count, is the floor, so compiler-generated lemmas may vary between Lean
versions without changing the outcome. -/
open Lean Elab Command

def listedTheorems : Array Name := #[
  `Discovery.Ring.slopes_collide,
  `Discovery.Ring.flip_vel,
  `Discovery.Ring.flip_Q,
  `Discovery.Ring.flip_flow,
  `Discovery.Ring.flip_trace,
  `Discovery.Ring.quarter_turn_blind,
  `Discovery.Ring.Jet.index_pos,
  `Discovery.Ring.Jet.scale_index,
  `Discovery.Ring.Jet.mul_index,
  `Discovery.Ring.Jet.orbit,
  `Discovery.Ring.Jet.stretch_ge,
  `Discovery.Ring.Jet.fits_iff,
  `Discovery.Ring.Jet.ambiguous_iff,
  `Discovery.Contacts.pair_iff,
  `Discovery.Contacts.all_iff,
  `Discovery.Contacts.quarter,
  `Discovery.Contacts.third,
  `Discovery.Contacts.half,
  `Discovery.Crystal.signal_nonneg,
  `Discovery.Crystal.clean_iff,
  `Discovery.Crystal.orbit_iff,
  `Discovery.Crystal.terminal_necessary,
  `Discovery.Crystal.replication_iff,
  `Discovery.Ring.curvature_eq,
  `Discovery.Ring.second_derivative,
  `Discovery.Ring.pulse_eq,
  `Discovery.ratio_iff,
  `Discovery.collision_iff_band,
  `Discovery.keep_top,
  `Discovery.compress_pair,
  `Discovery.compress_robust,
  `Discovery.split_budget,
  `Discovery.collision_iff_trim,
  `Discovery.proportional,
  `Discovery.same_support,
  `Discovery.copies_iff,
  `Discovery.level_pos,
  `Discovery.two_level_necessary,
  `Discovery.two_level_iff,
  `Discovery.compression_sharp,
  `Discovery.three_ratios,
  `Discovery.Ring.model_pos,
  `Discovery.Ring.indices,
  `Discovery.Ring.three_tests,
  `Discovery.Ring.separation_iff,
  `Discovery.Ring.pulse_iff,
  `Discovery.Ring.best_spec,
  `Discovery.Ring.equal_at_best,
  `Discovery.Ring.best_cos,
  `Discovery.Ring.strict_max,
  `Discovery.Ring.optimal,
  `Discovery.Ring.best_threshold,
  `Discovery.Ring.certified_bracket,
  `Discovery.Ring.pair_schedule_iff,
  `Discovery.Ring.min_pair_cost,
  `Discovery.trial_iff,
  `Discovery.Ring.exact_fit,
  `Discovery.Ring.robust_iff,
  `Discovery.Ring.optimal_robust,
  `Discovery.Ring.wide_robust,
  `Discovery.Ring.slope_eq,
  `Discovery.Ring.one_B,
  `Discovery.Ring.one_C,
  `Discovery.Ring.readout_eq,
  `Discovery.Ring.snapshot_eq,
  `Discovery.Ring.slope_redundant,
  `Discovery.Ring.overlap_iff,
  `Discovery.Ring.snapshot_iff,
  `Discovery.Ring.optimal_snapshots,
  `Discovery.Ring.wide_iff,
  `Discovery.Ring.wide_spec,
  `Discovery.Ring.wide_works,
  `Discovery.Ring.halfturn_tie,
  `Discovery.Ring.floor_collision,
  `Discovery.Entropy.dphi,
  `Discovery.Entropy.log_step,
  `Discovery.Entropy.binary_strict,
  `Discovery.Entropy.phi_lower,
  `Discovery.Entropy.edge_upper,
  `Discovery.Entropy.energy_nonneg,
  `Discovery.Entropy.sqrt_bound,
  `Discovery.Entropy.prod_nonneg,
  `Discovery.Entropy.prod_upper,
  `Discovery.Entropy.entropy_lower,
  `Discovery.Entropy.close_order,
  `Discovery.Gasket.corners,
  `Discovery.Gasket.lift_inside,
  `Discovery.Gasket.root_cover,
  `Discovery.Gasket.cost_next,
  `Discovery.Gasket.cost_ge,
  `Discovery.Gasket.cost_pos,
  `Discovery.Gasket.shift_ge,
  `Discovery.Gasket.shift_next,
  `Discovery.Gasket.side,
  `Discovery.Gasket.radius,
  `Discovery.Code240.contact_control,
  `Discovery.Code240.orthogonal_control,
  `Discovery.Code240.contact_rate,
  `Discovery.Code240.orthogonal_rate,
  `Discovery.Code240.both_infima,
  `Discovery.Code240.contact_entropy,
  `Discovery.Gasket.cell_bound,
  `Discovery.Gasket.sharp_osc,
  `Discovery.Gasket.extremal_energy,
  `Discovery.Gasket.diameter_exact,
  `Discovery.Gasket.limit_osc,
  `Discovery.Gasket.sum_cells,
  `Discovery.Gasket.weight_nonneg,
  `Discovery.Gasket.energy_eq,
  `Discovery.Gasket.prod_eq,
  `Discovery.Entropy.scalar_constant,
  `Discovery.Entropy.disconnected_zero,
  `Discovery.Entropy.disconnected_minimum,
  `Discovery.Gasket.necessary,
  `Discovery.Gasket.sharp_rate,
  `Discovery.Gasket.infimum,
  `Discovery.Gasket.local_infimum,
  `Discovery.Gasket.counterexample,
  `Discovery.Green.weight_nn,
  `Discovery.Green.parts,
  `Discovery.Green.form_sq,
  `Discovery.Green.dual,
  `Discovery.Green.drop_control,
  `Discovery.Green.lap_sub,
  `Discovery.Green.controls_iff,
  `Discovery.Green.rate_of_controls,
  `Discovery.Gasket.dirichlet_diameter,
  `Discovery.Gasket.entropy_twelve,
  `Discovery.Gasket.decay_support,
  `Discovery.Gasket.decay_twelve,
  `Discovery.Gasket.variation_twelve,
  `Discovery.Gasket.physical_decay,
  `Discovery.Code240.adj_sym,
  `Discovery.Code240.adj_nn,
  `Discovery.Code240.degree,
  `Discovery.Code240.delta_eq,
  `Discovery.Code240.hits_contact,
  `Discovery.Code240.hits_ortho,
  `Discovery.Code240.kernel_eval,
  `Discovery.Code240.drop_eval,
  `Discovery.Code240.lap_eval,
  `Discovery.Entropy.network,
  `Discovery.Entropy.pair_upper,
  `Discovery.Entropy.pair_equiv,
  `Discovery.Entropy.pair_probe,
  `Discovery.Entropy.variance_nonneg,
  `Discovery.Entropy.finite_probe,
  `Discovery.Entropy.close_order_small,
  `Discovery.Entropy.variance_local,
  `Discovery.Entropy.variance_necessary,
  `Discovery.Entropy.linked_bound,
  `Discovery.Entropy.cut,
  `Discovery.Entropy.link_iff,
  `Discovery.Entropy.resistance_spec,
  `Discovery.Entropy.diameter_spec,
  `Discovery.Entropy.gap_lt,
  `Discovery.Entropy.gap_control,
  `Discovery.Entropy.entropy_control,
  `Discovery.Entropy.entropy_le_half_osc,
  `Discovery.Entropy.StrictInf.infimum,
  `Discovery.Entropy.rate_lemma,
  `Discovery.Entropy.local_pair_iff,
  `Discovery.Entropy.pair_rate,
  `Discovery.Entropy.pair_infimum,
  `Discovery.Entropy.local_positive_iff,
  `Discovery.Entropy.sharp_rate,
  `Discovery.Entropy.sharp_infimum,
  `Discovery.Entropy.positive_infimum,
  `Discovery.Entropy.local_infimum,
  `Discovery.Entropy.spread_on,
  `Discovery.Entropy.spread,
  `Discovery.Entropy.uniform_upper,
  `Discovery.Entropy.positive_iff,
  `Discovery.Entropy.uniform_iff,
  `Discovery.Entropy.sharp_entropy,
  `Discovery.Entropy.sharp_pair
]

set_option maxHeartbeats 0 in
run_cmd do
  let env <- getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let isDiscovery (m : Name) : Bool := (`Discovery).isPrefixOf m
  let mut roots : Array Name := #[]
  let mut modules := 0
  let mut theorems := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if isDiscovery modName then
      modules := modules + 1
      for ci in md.constants do
        if ci.isAxiom then throwError "Axiom {ci.name} declared in Discovery module {modName}"
        if ci.isUnsafe then
          if ci.name.isInternal then continue
          throwError "Unsafe declaration {ci.name} in {modName}"
        roots := roots.push ci.name
        if ci matches .thmInfo _ then theorems := theorems + 1
  if theorems == 0 then throwError "No theorems found in Discovery modules"
  for n in listedTheorems do
    let some ci := env.find? n | throwError "Listed theorem {n} is missing"
    unless ci matches .thmInfo _ do throwError "Listed name {n} is not a theorem"
    let some idx := env.getModuleIdxFor? n | throwError "Listed theorem {n} has no defining module"
    let m := env.header.moduleNames[idx.toNat]!
    unless isDiscovery m do throwError "Listed theorem {n} is defined in {m}, not a Discovery module"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  if state.axioms.any (fun a => !ok.contains a) then
    for r in roots do
      for a in <- liftCoreM (collectAxioms r) do
        unless ok.contains a do throwError "{r} depends on unexpected axiom {a}"
    throwError "Unexpected axioms {state.axioms} not attributed to a root"
  logInfo m!"Discovery audit: {modules} modules, {roots.size} declarations, {theorems} theorems, {listedTheorems.size} listed theorems present; axioms used: {state.axioms}"
