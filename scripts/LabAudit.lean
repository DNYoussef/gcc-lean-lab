import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.DeclarationRange

/-! Shared checks for the lab's standalone audit commands.
Lean can merge theorems of the same name and type while retaining
different proofs in the imported modules. Check every stored copy of
a reachable name, even inside a dependency. This is conservative when
another import happens to supply an unrelated proof of that same name. -/

open Lean

namespace LabAudit

/-- Use the named module's own metadata, even when another module
supplies a theorem of the same name and type. -/
def entry? (env : Environment) (mod n : Name) : Option ConstantInfo := do
  let i <- env.getModuleIdx? mod
  env.header.moduleData[i.toNat]!.constants.find? fun ci => ci.name == n

def hasTheorem (env : Environment) (mod n : Name) : Bool :=
  entry? env mod n matches some (.thmInfo _)

/-- The same exported/server alternatives as findDeclarationRangesCore?,
but look up the ranges for this particular copy. -/
def line? (env : Environment) (mod n : Name) : Option Nat := do
  let i <- env.getModuleIdx? mod
  for level in [OLeanLevel.exported, .server] do
    for (id, span) in declRangeExt.getModuleEntries (level := level) env i do
      if id == n then return span.selectionRange.pos.line
  none

/-- Extend the standard dependency walk to the copies that merging can hide. -/
def collect (env : Environment) (roots : Array Name) : CollectAxioms.State := Id.run do
  let (_, initial) := ((roots.forM CollectAxioms.collect).run env).run {}
  -- The module index records the first owner. A second owner flags
  -- the name, but either proof could be in the merged environment.
  let mut shared : Std.HashSet Name := {}
  for md in env.header.moduleData, i in [:env.header.moduleData.size] do
    for n in md.constNames do
      if let some owner := env.getModuleIdxFor? n then
        if owner.toNat != i then shared := shared.insert n
  if shared.isEmpty then return initial
  let mut pending := #[]
  for md in env.header.moduleData do
    for ci in md.constants do
      if shared.contains ci.name then pending := pending.push ci
  let mut state := initial
  -- Following one copy can make another shared helper reachable.
  -- Every pass either stops or removes at least one pending copy.
  for _ in [:pending.size] do
    let mut later := #[]
    for ci in pending do
      if state.visited.contains ci.name then
        if ci.isAxiom && !state.axioms.contains ci.name then
          state := { state with axioms := state.axioms.push ci.name }
        for n in ci.getUsedConstantsAsSet do
          let (_, next) := ((CollectAxioms.collect n).run env).run state
          state := next
      else later := later.push ci
    if later.size == pending.size then break
    pending := later
  return state

end LabAudit
