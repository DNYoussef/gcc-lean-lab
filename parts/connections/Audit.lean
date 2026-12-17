import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Axiom audit for the Connections library and the base library GccLeanLab. Run with
`lake env lean parts/connections/Audit.lean` after `lake build Connections GccLeanLab`.

The umbrella Connections.lean imports only some of the modules, while Lake builds
every file matched by the glob Connections.*. So this file imports nothing from
the libraries. It lists every .lean file under parts/connections and GccLeanLab, turns each path
into a module name, and loads exactly those modules with importModules. A file
added later is audited without any edit here.

The audit fails when:
- no module or no theorem is found;
- a library module declares an axiom, or a non-internal unsafe constant;
- a safe library constant depends, transitively, on an axiom other than
  propext, Classical.choice and Quot.sound (sorryAx included).
Dependencies are walked once over all roots, with one shared visited set. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let src : System.FilePath := "parts/connections"
  -- Excluded: Audit (this file) and VectorGen, the gccvectors program, which states no theorem
  -- and is built by its own step.
  let excluded : List Name := [`Audit, `GccLeanLab.VectorGen]
  let mut mods : Array Name := #[]
  for p in <- src.walkDir do
    if p.extension == some "lean" then
      let m <- moduleNameOfFileName p (some src)
      unless excluded.contains m do mods := mods.push m
  if mods.isEmpty then throwError "No source files found under {src}"
  let own := mods.size
  let base : System.FilePath := "GccLeanLab"
  for p in <- base.walkDir do
    if p.extension == some "lean" then
      let m <- moduleNameOfFileName p (some ".")
      unless excluded.contains m do mods := mods.push m
  if mods.size == own then throwError "No source files found under {base}"
  let env <- importModules (mods.map fun m => { module := m }) {}
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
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
  let mut theorems := 0
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "Module {m} was not loaded"
    for ci in env.header.moduleData[idx.toNat]!.constants do
      if ci.isAxiom then throwError "Axiom {ci.name} declared in {m}"
      if ci.isUnsafe && !ci.name.isInternal then throwError "Unsafe declaration {ci.name} in {m}"
      if ci.isUnsafe then continue
      roots := roots.push ci.name
      if ci matches .thmInfo _ then theorems := theorems + 1
  if theorems == 0 then throwError "No theorems found"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  let bad := state.axioms.filter (fun a => !ok.contains a)
  unless bad.isEmpty do
    let users := roots.filter fun r =>
      match env.find? r with
      | some ci => let used := ci.getUsedConstantsAsSet; bad.any (fun a => used.contains a)
      | none => false
    throwError "Unexpected axioms {bad}; library constants using them directly: {users}"
  logInfo m!"Connections audit: {own} modules and {mods.size - own} of GccLeanLab, {roots.size} declarations, {theorems} theorems; axioms used: {state.axioms}"
