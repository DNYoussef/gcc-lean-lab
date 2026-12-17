import Discovery
import Lean.Util.CollectAxioms

/-! Axiom audit for the Discovery library. Run with
`lake env lean parts/discovery/Audit.lean`.

The audited declarations are every constant whose defining module is
`Discovery` or `Discovery.*`, private and compiler-generated ones included.
Selection is by defining module, not by name, so a declaration placed in
namespace Discovery by another module is not audited, and a Discovery
declaration in another namespace is. The audit fails when:
- an audited declaration is an axiom;
- an audited declaration is unsafe, whatever its visibility;
- no audited declaration is a theorem (one count over all Discovery modules,
  not one per module);
- a listed theorem below is missing, is not a theorem, or is defined in a
  module other than the one paired with it;
- an audited declaration depends on an axiom other than propext,
  Classical.choice and Quot.sound.
The listed names are the public theorems of the two original Lean 4.19 audits
(74 + 102), each paired with the module its source audit placed it in. The
list, not a count, is the floor, so compiler-generated lemmas may vary
between Lean versions without changing the outcome. -/
open Lean Elab Command

def listedTheorems : Array (Prod Name Name) := #[
  (`Discovery.Ring.slopes_collide, `Discovery.Blind),
  (`Discovery.Ring.flip_vel, `Discovery.Blind),
  (`Discovery.Ring.flip_Q, `Discovery.Blind),
  (`Discovery.Ring.flip_flow, `Discovery.Blind),
  (`Discovery.Ring.flip_trace, `Discovery.Blind),
  (`Discovery.Ring.quarter_turn_blind, `Discovery.Blind),
  (`Discovery.Ring.Jet.index_pos, `Discovery.Calibration),
  (`Discovery.Ring.Jet.scale_index, `Discovery.Calibration),
  (`Discovery.Ring.Jet.mul_index, `Discovery.Calibration),
  (`Discovery.Ring.Jet.orbit, `Discovery.Calibration),
  (`Discovery.Ring.Jet.stretch_ge, `Discovery.Calibration),
  (`Discovery.Ring.Jet.fits_iff, `Discovery.Calibration),
  (`Discovery.Ring.Jet.ambiguous_iff, `Discovery.Calibration),
  (`Discovery.Contacts.pair_iff, `Discovery.Contacts),
  (`Discovery.Contacts.all_iff, `Discovery.Contacts),
  (`Discovery.Contacts.quarter, `Discovery.Contacts),
  (`Discovery.Contacts.third, `Discovery.Contacts),
  (`Discovery.Contacts.half, `Discovery.Contacts),
  (`Discovery.Crystal.signal_nonneg, `Discovery.Crystal),
  (`Discovery.Crystal.clean_iff, `Discovery.Crystal),
  (`Discovery.Crystal.orbit_iff, `Discovery.Crystal),
  (`Discovery.Crystal.terminal_necessary, `Discovery.Crystal),
  (`Discovery.Crystal.replication_iff, `Discovery.Crystal),
  (`Discovery.Ring.curvature_eq, `Discovery.Curvature),
  (`Discovery.Ring.second_derivative, `Discovery.Curvature),
  (`Discovery.Ring.pulse_eq, `Discovery.Curvature),
  (`Discovery.ratio_iff, `Discovery.Design),
  (`Discovery.collision_iff_band, `Discovery.Design),
  (`Discovery.keep_top, `Discovery.Design),
  (`Discovery.compress_pair, `Discovery.Design),
  (`Discovery.compress_robust, `Discovery.Design),
  (`Discovery.split_budget, `Discovery.Faults),
  (`Discovery.collision_iff_trim, `Discovery.Faults),
  (`Discovery.proportional, `Discovery.Faults),
  (`Discovery.same_support, `Discovery.Faults),
  (`Discovery.copies_iff, `Discovery.Faults),
  (`Discovery.level_pos, `Discovery.Levels),
  (`Discovery.two_level_necessary, `Discovery.Levels),
  (`Discovery.two_level_iff, `Discovery.Levels),
  (`Discovery.compression_sharp, `Discovery.Levels),
  (`Discovery.three_ratios, `Discovery.Levels),
  (`Discovery.Ring.model_pos, `Discovery.Optimal),
  (`Discovery.Ring.indices, `Discovery.Optimal),
  (`Discovery.Ring.three_tests, `Discovery.Optimal),
  (`Discovery.Ring.separation_iff, `Discovery.Optimal),
  (`Discovery.Ring.pulse_iff, `Discovery.Optimal),
  (`Discovery.Ring.best_spec, `Discovery.Optimal),
  (`Discovery.Ring.equal_at_best, `Discovery.Optimal),
  (`Discovery.Ring.best_cos, `Discovery.Optimal),
  (`Discovery.Ring.strict_max, `Discovery.Optimal),
  (`Discovery.Ring.optimal, `Discovery.Optimal),
  (`Discovery.Ring.best_threshold, `Discovery.Optimal),
  (`Discovery.Ring.certified_bracket, `Discovery.Optimal),
  (`Discovery.Ring.pair_schedule_iff, `Discovery.Pairs),
  (`Discovery.Ring.min_pair_cost, `Discovery.Pairs),
  (`Discovery.trial_iff, `Discovery.Protocol),
  (`Discovery.Ring.exact_fit, `Discovery.Protocol),
  (`Discovery.Ring.robust_iff, `Discovery.Protocol),
  (`Discovery.Ring.optimal_robust, `Discovery.Protocol),
  (`Discovery.Ring.wide_robust, `Discovery.Protocol),
  (`Discovery.Ring.slope_eq, `Discovery.Ring),
  (`Discovery.Ring.one_B, `Discovery.Ring),
  (`Discovery.Ring.one_C, `Discovery.Ring),
  (`Discovery.Ring.readout_eq, `Discovery.Ring),
  (`Discovery.Ring.snapshot_eq, `Discovery.Snapshots),
  (`Discovery.Ring.slope_redundant, `Discovery.Snapshots),
  (`Discovery.Ring.overlap_iff, `Discovery.Snapshots),
  (`Discovery.Ring.snapshot_iff, `Discovery.Snapshots),
  (`Discovery.Ring.optimal_snapshots, `Discovery.Snapshots),
  (`Discovery.Ring.wide_iff, `Discovery.Wide),
  (`Discovery.Ring.wide_spec, `Discovery.Wide),
  (`Discovery.Ring.wide_works, `Discovery.Wide),
  (`Discovery.Ring.halfturn_tie, `Discovery.Wide),
  (`Discovery.Ring.floor_collision, `Discovery.Wide),
  (`Discovery.Entropy.dphi, `Discovery.Binary),
  (`Discovery.Entropy.log_step, `Discovery.Binary),
  (`Discovery.Entropy.binary_strict, `Discovery.Binary),
  (`Discovery.Entropy.phi_lower, `Discovery.Bounds),
  (`Discovery.Entropy.edge_upper, `Discovery.Bounds),
  (`Discovery.Entropy.energy_nonneg, `Discovery.Bounds),
  (`Discovery.Entropy.sqrt_bound, `Discovery.Bounds),
  (`Discovery.Entropy.prod_nonneg, `Discovery.Bounds),
  (`Discovery.Entropy.prod_upper, `Discovery.Bounds),
  (`Discovery.Entropy.entropy_lower, `Discovery.Bounds),
  (`Discovery.Entropy.close_order, `Discovery.Bounds),
  (`Discovery.Gasket.corners, `Discovery.Cell),
  (`Discovery.Gasket.lift_inside, `Discovery.Cell),
  (`Discovery.Gasket.root_cover, `Discovery.Cell),
  (`Discovery.Gasket.cost_next, `Discovery.Cell),
  (`Discovery.Gasket.cost_ge, `Discovery.Cell),
  (`Discovery.Gasket.cost_pos, `Discovery.Cell),
  (`Discovery.Gasket.shift_ge, `Discovery.Cell),
  (`Discovery.Gasket.shift_next, `Discovery.Cell),
  (`Discovery.Gasket.side, `Discovery.Cell),
  (`Discovery.Gasket.radius, `Discovery.Cell),
  (`Discovery.Code240.contact_control, `Discovery.Code240),
  (`Discovery.Code240.orthogonal_control, `Discovery.Code240),
  (`Discovery.Code240.contact_rate, `Discovery.Code240),
  (`Discovery.Code240.orthogonal_rate, `Discovery.Code240),
  (`Discovery.Code240.both_infima, `Discovery.Code240),
  (`Discovery.Code240.contact_entropy, `Discovery.Code240),
  (`Discovery.Gasket.cell_bound, `Discovery.Diameter),
  (`Discovery.Gasket.sharp_osc, `Discovery.Diameter),
  (`Discovery.Gasket.extremal_energy, `Discovery.Diameter),
  (`Discovery.Gasket.diameter_exact, `Discovery.Diameter),
  (`Discovery.Gasket.limit_osc, `Discovery.Diameter),
  (`Discovery.Gasket.sum_cells, `Discovery.Edges),
  (`Discovery.Gasket.weight_nonneg, `Discovery.Edges),
  (`Discovery.Gasket.energy_eq, `Discovery.Edges),
  (`Discovery.Gasket.prod_eq, `Discovery.Edges),
  (`Discovery.Entropy.scalar_constant, `Discovery.Extremes),
  (`Discovery.Entropy.disconnected_zero, `Discovery.Extremes),
  (`Discovery.Entropy.disconnected_minimum, `Discovery.Extremes),
  (`Discovery.Gasket.necessary, `Discovery.GasketSharp),
  (`Discovery.Gasket.sharp_rate, `Discovery.GasketSharp),
  (`Discovery.Gasket.infimum, `Discovery.GasketSharp),
  (`Discovery.Gasket.local_infimum, `Discovery.GasketSharp),
  (`Discovery.Gasket.counterexample, `Discovery.GasketSharp),
  (`Discovery.Green.weight_nn, `Discovery.Green),
  (`Discovery.Green.parts, `Discovery.Green),
  (`Discovery.Green.form_sq, `Discovery.Green),
  (`Discovery.Green.dual, `Discovery.Green),
  (`Discovery.Green.drop_control, `Discovery.Green),
  (`Discovery.Green.lap_sub, `Discovery.Green),
  (`Discovery.Green.controls_iff, `Discovery.Green),
  (`Discovery.Green.rate_of_controls, `Discovery.Green),
  (`Discovery.Gasket.dirichlet_diameter, `Discovery.Heat),
  (`Discovery.Gasket.entropy_twelve, `Discovery.Heat),
  (`Discovery.Gasket.decay_support, `Discovery.Heat),
  (`Discovery.Gasket.decay_twelve, `Discovery.Heat),
  (`Discovery.Gasket.variation_twelve, `Discovery.Heat),
  (`Discovery.Gasket.physical_decay, `Discovery.Heat),
  (`Discovery.Code240.adj_sym, `Discovery.Kernels),
  (`Discovery.Code240.adj_nn, `Discovery.Kernels),
  (`Discovery.Code240.degree, `Discovery.Kernels),
  (`Discovery.Code240.delta_eq, `Discovery.Kernels),
  (`Discovery.Code240.hits_contact, `Discovery.Kernels),
  (`Discovery.Code240.hits_ortho, `Discovery.Kernels),
  (`Discovery.Code240.kernel_eval, `Discovery.Kernels),
  (`Discovery.Code240.drop_eval, `Discovery.Kernels),
  (`Discovery.Code240.lap_eval, `Discovery.Kernels),
  (`Discovery.Entropy.network, `Discovery.Pair),
  (`Discovery.Entropy.pair_upper, `Discovery.Pair),
  (`Discovery.Entropy.pair_equiv, `Discovery.Pair),
  (`Discovery.Entropy.pair_probe, `Discovery.Pair),
  (`Discovery.Entropy.variance_nonneg, `Discovery.Probes),
  (`Discovery.Entropy.finite_probe, `Discovery.Probes),
  (`Discovery.Entropy.close_order_small, `Discovery.Probes),
  (`Discovery.Entropy.variance_local, `Discovery.Probes),
  (`Discovery.Entropy.variance_necessary, `Discovery.Probes),
  (`Discovery.Entropy.linked_bound, `Discovery.Resistance),
  (`Discovery.Entropy.cut, `Discovery.Resistance),
  (`Discovery.Entropy.link_iff, `Discovery.Resistance),
  (`Discovery.Entropy.resistance_spec, `Discovery.Resistance),
  (`Discovery.Entropy.diameter_spec, `Discovery.Resistance),
  (`Discovery.Entropy.gap_lt, `Discovery.Scalar),
  (`Discovery.Entropy.gap_control, `Discovery.Scalar),
  (`Discovery.Entropy.entropy_control, `Discovery.Scalar),
  (`Discovery.Entropy.entropy_le_half_osc, `Discovery.Scalar),
  (`Discovery.Entropy.StrictInf.infimum, `Discovery.SharpRate),
  (`Discovery.Entropy.rate_lemma, `Discovery.SharpRate),
  (`Discovery.Entropy.local_pair_iff, `Discovery.SharpRate),
  (`Discovery.Entropy.pair_rate, `Discovery.SharpRate),
  (`Discovery.Entropy.pair_infimum, `Discovery.SharpRate),
  (`Discovery.Entropy.local_positive_iff, `Discovery.SharpRate),
  (`Discovery.Entropy.sharp_rate, `Discovery.SharpRate),
  (`Discovery.Entropy.sharp_infimum, `Discovery.SharpRate),
  (`Discovery.Entropy.positive_infimum, `Discovery.SharpRate),
  (`Discovery.Entropy.local_infimum, `Discovery.SharpRate),
  (`Discovery.Entropy.spread_on, `Discovery.Uniform),
  (`Discovery.Entropy.spread, `Discovery.Uniform),
  (`Discovery.Entropy.uniform_upper, `Discovery.Uniform),
  (`Discovery.Entropy.positive_iff, `Discovery.Uniform),
  (`Discovery.Entropy.uniform_iff, `Discovery.Uniform),
  (`Discovery.Entropy.sharp_entropy, `Discovery.Uniform),
  (`Discovery.Entropy.sharp_pair, `Discovery.Uniform)
]

set_option maxHeartbeats 0 in
run_cmd do
  let env <- getEnv
  -- Coverage: the project modules in this environment must be exactly the .lean files
  -- under parts/discovery, so a dropped import or a file that nothing imports fails here.
  -- Excluded: Audit (this file).
  let src : System.FilePath := "parts/discovery"
  let excluded : List Name := [`Audit]
  let mut onDisk : Array Name := #[]
  for p in <- src.walkDir do
    if p.extension == some "lean" then
      let m <- moduleNameOfFileName p (some src)
      unless excluded.contains m do onDisk := onDisk.push m
  if onDisk.isEmpty then throwError "No source files found under {src}"
  let tops := onDisk.map (fun m => m.getRoot)
  let inEnv := env.header.moduleNames.filter (fun m => tops.contains m.getRoot)
  for m in onDisk do
    unless inEnv.contains m do throwError "{m} is on disk under {src} but not imported"
  for m in inEnv do
    unless onDisk.contains m do throwError "{m} is imported but has no file under {src}"
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let isDiscovery (m : Name) : Bool := (`Discovery).isPrefixOf m
  -- Check every stored copy of every constant in every loaded module that is not from a
  -- package. Lean merges equal-typed theorems of two modules into one constant, so a walk
  -- by name can follow the clean copy and miss a sorry in the other, or in its helpers.
  let packages := [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq,
    `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient, `Cli]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless packages.contains mod.getRoot do
      for ci in data.constants do
        for c in ci.getUsedConstantsAsSet do
          if env.find? c matches some (.axiomInfo _) then
            unless [``propext, ``Classical.choice, ``Quot.sound].contains c do
              throwError "{ci.name} in {mod} uses axiom {c}"
  let mut roots : Array Name := #[]
  let mut modules := 0
  let mut theorems := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if isDiscovery modName then
      modules := modules + 1
      for ci in md.constants do
        if ci.isAxiom then throwError "Axiom {ci.name} declared in Discovery module {modName}"
        if ci.isUnsafe then throwError "Unsafe declaration {ci.name} in Discovery module {modName}"
        roots := roots.push ci.name
        if ci matches .thmInfo _ then theorems := theorems + 1
  if theorems == 0 then throwError "No theorems found in Discovery modules"
  for (n, expected) in listedTheorems do
    let some ci := env.find? n | throwError "Listed theorem {n} is missing"
    unless ci matches .thmInfo _ do throwError "Listed name {n} is not a theorem"
    let some idx := env.getModuleIdxFor? n | throwError "Listed theorem {n} has no defining module"
    let m := env.header.moduleNames[idx.toNat]!
    unless m == expected do throwError "Listed theorem {n} is defined in {m}, expected {expected}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  if state.axioms.any (fun a => !ok.contains a) then
    for r in roots do
      for a in <- liftCoreM (collectAxioms r) do
        unless ok.contains a do throwError "{r} depends on unexpected axiom {a}"
    throwError "Unexpected axioms {state.axioms} not attributed to a root"
  logInfo m!"Discovery audit: {modules} modules, {roots.size} declarations, {theorems} theorems, {listedTheorems.size} listed theorems in their modules; axioms used: {state.axioms}"
