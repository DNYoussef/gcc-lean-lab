import GKResearchLab
import LabAudit
import Lean.DeclarationRange
import Lean.Meta.Instances
import Lean.Structure

/-! Fail the build if any safe kernel declaration in a toolkit module depends on an
unapproved axiom, including the placeholder axiom. Checks private helpers,
instances and safe generated constants as well as the public interface. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  -- Coverage: the project modules in this environment must be exactly the .lean files
  -- under parts/gk, so a dropped import or a file that nothing imports fails here.
  -- Excluded: Audit (this file) and Examples, which is not in any library target.
  let src : System.FilePath := "parts/gk"
  let excluded : List Name := [`Audit, `Examples]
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
  let mut roots : Array Name := #[]
  let mut publicModules : NameSet := {}
  let mut modules := 0
  let mut sourceNames : Std.HashMap Name Name := {}
  let mut thms := 0
  let mut other := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if onDisk.contains modName then
      modules := modules + 1
      publicModules := publicModules.insert modName
      for ci in md.constants do
        if ci.isUnsafe && !ci.name.isInternal then throwError "Unsafe declaration {ci.name}"
        if ci.isUnsafe then continue
        roots := roots.push ci.name
        if ci.isAxiom then throwError "Project axiom {ci.name}"
  let index := (<- IO.FS.readFile "parts/gk/docs/LabAll.tsv").replace "\r\n" "\n"
  if index.contains '\r' then throwError "Stray carriage return in parts/gk/docs/LabAll.tsv"
  let lines := index.splitOn "\n"
  unless lines.headD "" == "module\tline\tkind\tname" do
    throwError "Unexpected header in parts/gk/docs/LabAll.tsv: {lines.headD ""}"
  for line in lines.drop 1 do
    if line.isEmpty then continue
    let [mod, sourceLine, kind, id] := line.splitOn "\t" | throwError "Malformed index row {line}"
    let n := id.toName
    if sourceNames.contains n then throwError "Duplicate source entry {n}"
    sourceNames := sourceNames.insert n mod.toName
    unless publicModules.contains mod.toName do throwError "Index entry outside this part {n}"
    let some ci := LabAudit.entry? env mod.toName n | throwError "Missing {n} in {mod}"
    let some pos := LabAudit.line? env mod.toName n | throwError "No source location for {n}"
    unless sourceLine.toNat? == some pos do
      throwError "Stale source line for {n}, expected {pos}"
    let properKind := match ci with
      | .thmInfo _ => kind == "theorem" || kind == "lemma"
      | .inductInfo _ => kind == (if isStructure env n then "structure" else "inductive")
      | .defnInfo v => kind == (if v.hints.isAbbrev then "abbrev" else "def")
      | _ => false
    unless properKind do throwError "Incorrect index kind {kind} for {n}"
    if ci matches .thmInfo _ then
      thms := thms + 1
    else
      other := other + 1
  -- Count user declarations with source locations, omitting generated
  -- constructors and projections. Instances still undergo the axiom check.
  -- In Gasket, @[ext] and deriving DecidableEq generate declarations
  -- whose source positions point at the attribute or deriving clause.
  let generated := [``GK.Gasket.Tri.ext, ``GK.Gasket.Tri.ext_iff,
                    ``GK.Gasket.instDecidableEqCell.decEq,
                    ``GK.Gasket.instDecidableEqVertex.decEq]
  for modName in env.header.moduleNames, md in env.header.moduleData do
    unless publicModules.contains modName do continue
    for ci in md.constants do
      let n := ci.name
      if ci.isUnsafe || generated.contains n then continue
      if n.isInternal || isPrivateName n || env.isProjectionFn n || Meta.isInstanceCore env n then
        continue
      if ci matches .ctorInfo _ then continue
      if (LabAudit.line? env modName n).isSome then
        unless sourceNames[n]? == some modName do throwError "Unindexed declaration {n} in {modName}"
  if roots.isEmpty then throwError "No project declarations were imported"
  -- The index row count is pinned: an emptied or truncated index fails here.
  unless thms + other == 1872 do throwError "Expected 1872 index entries, found {thms + other}"
  let state := LabAudit.collect env roots
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom dependency {a}"
  logInfo m!"Audited {roots.size} safe kernel declarations from {modules} project modules."
  logInfo m!"Checked {thms} named theorems and {other} other public entries against the source index."
  logInfo m!"Transitive axiom dependencies {state.axioms}"
