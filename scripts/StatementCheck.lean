import Lean
import Batteries.Tactic.Lint

/-! A second reading of theorem statements. Lean checks that a proof fits its
statement, not that the statement says what was meant. An argument that the
proof never uses is a sign that the two may differ.

Run `lake env lean scripts/StatementCheck.lean` from the repository root after
building the eight libraries below. It runs the unusedArguments linter of
Batteries on their theorem declarations. It fails when the set of theorem names
and reported argument positions differs from scripts/unused_hypotheses.txt. To accept a
finding, read the statement, then add the line that the failure prints.

The linter skips private and other internal declarations. The check does not read
the Audit.lean and Examples.lean files, `research` or `studies`,
and it cannot see a true theorem that is about the wrong claim. -/
open Lean Elab Command

def libraries : List (Prod String String) := [
  ("GccLeanLab", "."), ("parts/gk", "parts/gk"), ("parts/crossmath", "parts/crossmath"),
  ("parts/synergetics", "parts/synergetics"), ("parts/connections", "parts/connections"),
  ("parts/discovery", "parts/discovery"), ("parts/recon", "parts/recon"),
  ("parts/kuramoto", "parts/kuramoto")]

/-- The literal text of a linter message, with a bar in place of each embedded
name or type. Those are never rendered, so their text cannot pass for a position. -/
partial def outline : MessageData -> String
  | .withContext _ m | .withNamingContext _ m | .nest _ m | .group m | .tagged _ m => outline m
  | .compose a b => outline a ++ outline b
  | .ofFormatWithInfos f => f.fmt.pretty
  | _ => "|"

/-- Read "argument 3 | : |, argument 5 | : |" as 3 and 5. Refuse any other shape. -/
def positions (msg : MessageData) : Except String (List Nat) :=
  (outline msg).splitOn ", " |>.mapM fun entry =>
    match entry.splitOn " " with
    | ["argument", n, "|", ":", "|"] => match n.toNat? with
      | some k => .ok k
      | none => .error s!"Not a position: {entry}"
    | _ => .error s!"Unexpected linter message: {outline msg}"

/-- A planted example. Its second argument is unused, and its type mentions another. -/
theorem planted (n : Nat) (_ : "argument 5" = "argument 5") : n = n := rfl

set_option maxHeartbeats 0 in
run_cmd do
  let some msg <- liftTermElabM <| Batteries.Tactic.Lint.unusedArguments.test ``planted
    | throwError "The linter missed the planted unused argument"
  let read <- ofExcept (positions msg)
  unless read == [2] do throwError "The planted argument 2 was read as {read}"
  let mut paths : NameMap System.FilePath := ({} : NameMap _).insert `GccLeanLab "GccLeanLab.lean"
  for (folder, root) in libraries do
    let before := paths.size
    for p in <- System.FilePath.walkDir folder do
      if p.extension == some "lean" then
        let m <- moduleNameOfFileName p (some root)
        if m == `Audit || m == `Examples then continue
        if let some other := paths.find? m then throwError "Module {m} is both {other} and {p}"
        paths := paths.insert m p
    if paths.size == before then throwError "No source files found under {folder}"
  let mods := paths.toArray.map (fun x => x.1)
  let env <- importModules ((mods.push `Batteries.Tactic.Lint).map fun m => { module := m }) {}
  let mut theorems : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if mods.contains m then
      for c in d.constants do
        if c matches .thmInfo _ then theorems := theorems.insert c.name
  if theorems.isEmpty then throwError "No theorems found"
  let mut found : Array String := #[]
  let mut shown := m!""
  for n in theorems.toList do
    let result <- liftCoreM <| withEnv env <| Meta.MetaM.run' <| Batteries.Tactic.Lint.unusedArguments.test n
    if let some msg := result then
      let args <- ofExcept (positions msg)
      let line := s!"{n} {" ".intercalate (args.map toString)}"
      found := found.push line
      shown := shown ++ m!"\n{line}\n    {msg}"
  let listed := (<- IO.FS.lines "scripts/unused_hypotheses.txt").filter fun l => l != "" && !l.startsWith "#"
  let fresh := found.filter fun l => !listed.contains l
  let gone := listed.filter fun l => !found.contains l
  unless fresh.isEmpty && gone.isEmpty do
    throwError "Findings not in the list: {fresh}\nListed but no longer found: {gone}\nAll findings:{shown}"
  logInfo m!"Passed {theorems.size} theorems to the linter from {mods.size} modules. All {found.size} theorem findings are listed."
