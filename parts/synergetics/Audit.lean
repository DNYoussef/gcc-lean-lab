import Synergetics
import Fuller.Counts
import Fuller.Volumes
import LabAudit
import Lean.DeclarationRange

/-!
Audit every stored project declaration, including private helpers and
unreferenced definitions. Reject direct project axioms and any nonstandard
axiom reachable through transitive dependencies.
The dependency traversal shares work between roots.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  -- Coverage: the project modules in this environment must be exactly the .lean files
  -- under parts/synergetics, so a dropped import or a file that nothing imports fails here.
  -- Excluded: Audit (this file) and Examples, which is not in any library target.
  let src : System.FilePath := "parts/synergetics"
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
  let mut modules : NameSet := {}
  let mut theorems := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if onDisk.contains modName then
      for ci in data.constants do
        if ci.isAxiom then throwError "Axiom {ci.name} declared in {modName}"
        roots := roots.push ci.name
        if ci matches .thmInfo _ then
          if ci.isUnsafe then throwError "Unsafe theorem {ci.name} in {modName}"
          theorems := theorems + 1
          modules := modules.insert modName
  if theorems == 0 then throwError "No project theorems found"
  let state := LabAudit.collect env roots
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let bad := state.axioms.filter fun a => !allowed.contains a
  unless bad.isEmpty do
    throwError "Unexpected axiom dependencies {bad}"
  logInfo m!"Checked {theorems} theorem declarations across {modules.toList.length} project modules."
  logInfo m!"Axiom dependencies {state.axioms}"


-- Check the public theorem index against the actual imported environment.
run_cmd do
  let env ← getEnv
  let table := (<- IO.FS.readFile "parts/synergetics/ledger/Theorems.tsv").replace "\r\n" "\n"
  let lines := table.splitOn "\n"
  unless lines.headD "" == "theorem\tfile\tline" do
    throwError "Unexpected header in ledger/Theorems.tsv: {lines.headD ""}"
  let entries := (lines.drop 1).filter (fun row => row != "")
  -- The distinct name count is pinned: an emptied or truncated ledger fails here.
  let distinct := (entries.map fun row => ((row.splitOn "\t").headD "").toName).eraseDups.length
  unless distinct == 1375 do throwError "Expected 1375 distinct ledger names, found {distinct}"
  unless entries.length == distinct do throwError "Duplicate ledger entries"
  for row in entries do
    let [item, file, line] := row.splitOn "\t" | throwError "Malformed ledger row {row}"
    let n := item.toName
    let modName := ((file.dropEnd 5).toString.replace "/" ".").toName
    unless (`Synergetics).isPrefixOf modName && file == (modName.toString.replace "." "/") ++ ".lean" do
      throwError "Incorrect ledger file for {n}"
    unless LabAudit.hasTheorem env modName n do throwError "Missing theorem {n} in {modName}"
    let some pos := LabAudit.line? env modName n | throwError "No source location for {n}"
    unless line.toNat? == some pos do
      throwError "Stale ledger line for {n}, expected {pos}"
  logInfo m!"Checked all {entries.length} names in ledger/Theorems.tsv."
