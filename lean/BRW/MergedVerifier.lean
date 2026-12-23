module

public meta import Lean

public meta section

/-! Independent machine checks for the Dec23 ledger. The imported environment
is scanned by module, so private helpers and compiler-generated declarations
are not lost by filtering on a declaration's printed name. -/

namespace BRW.Merged.Verifier
open Lean Elab Command

def projectModule (n : Name) : Bool :=
  [`BRW, `LatticeProb, `BranchingProcess, `Solution].contains n.getRoot

/-- Project constants actually encountered when reading each public theorem. -/
structure Usage where
  main : Std.HashSet Name := {}
  flow : Std.HashSet Name := {}

/-- Resolve the ledger against the imported environment. Source anchors use
the actual declaration name position in the module that Lean loaded. -/
def locate (usage : Usage) (names : List Name) : CommandElabM Unit := do
  let env ← getEnv
  for n in names do
    let some idx := env.getModuleIdxFor? n | throwError "Missing import for {n}"
    let mod := env.header.moduleNames[idx]!
    unless mod.getRoot == `BRW || mod == `Solution do throwError "Non-project ledger item {n}"
    let some ranges ← Lean.findDeclarationRanges? n | throwError "Missing source location for {n}"
    let line := ranges.selectionRange.pos.line
    logInfo m!"audit location {n} {mod} line={line} main={usage.main.contains n} flow={usage.flow.contains n}"

/-- Check every imported project constant, including the two pinned supporting
libraries. Report modules separately so the index can compare the actual import
closure to the build plan. -/
def checkEnvironment (usage : Usage) : CommandElabM Unit := do
  let env ← getEnv
  let mut constants : Nat := 0
  let mut modules : Nat := 0
  for n in env.header.moduleNames, data in env.header.moduleData do
    if !projectModule n then continue
    modules := modules + 1
    constants := constants + data.constants.size
    let mut mainHits : Nat := 0
    let mut flowHits : Nat := 0
    for c in data.constants do
      if usage.main.contains c.name then mainHits := mainHits + 1
      if usage.flow.contains c.name then flowHits := flowHits + 1
      if let .axiomInfo _ := c then throwError "Unexpected postulate {c.name} from {n}"
      let axs ← Lean.collectAxioms c.name
      for dep in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "{c.name} in {n} depends on {dep}"
    logInfo m!"audit module {n} declarations={data.constants.size} main={mainHits} flow={flowHits}"
  logInfo m!"audit complete modules={modules} declarations={constants} unexpected=0"

/-- Walk the actual proof and type dependency graph. No declaration name on
the required or forbidden lists is allowed to disappear or be misspelled. -/
def checkRoutes (checks : List (Name × List Name × List Name)) : CommandElabM Usage := do
  let env ← getEnv
  let size := env.header.moduleData.foldl (fun n m ↦ n + m.constants.size) 1
  let mut cache : Std.HashMap Name (Array Name) := {}
  let mut failures : Nat := 0
  let mut usage : Usage := {}
  for (entry, required, excluded) in checks do
    for d in entry :: (required ++ excluded) do
      unless (env.find? d).isSome do throwError "Unrecognized dependency check {d}"
    let mut queue := [entry]
    let mut reached : Std.HashSet Name := {entry}
    for _ in [:size] do
      let n :: rest := queue | break
      queue := rest
      let mut children := #[]
      if let some ds := cache[n]? then
        children := ds
      else
        let some c := env.find? n | throwError "Missing declaration {n}"
        for d in c.getUsedConstantsAsSet do
          if let some idx := env.getModuleIdxFor? d then
            if projectModule (env.header.moduleNames[idx]!) then
              children := children.push d
        cache := cache.insert n children
      for d in children do
        unless reached.contains d do
          reached := reached.insert d
          queue := d :: queue
    unless queue.isEmpty do throwError "Unfinished dependency traversal for {entry}"
    if entry == `BRW.main_merged then usage := { usage with main := reached }
    if entry == `BRW.flow_merged then usage := { usage with flow := reached }
    let missing := required.filter fun d => !reached.contains d
    let unwanted := excluded.filter reached.contains
    if missing.isEmpty && unwanted.isEmpty then
      logInfo m!"audit proof {entry} reached={reached.size} required={required.length} excluded={excluded.length}"
    else
      failures := failures + 1
      logError m!"Invalid route {entry} missing={missing} unwanted={unwanted}"
  if failures > 0 then throwError "Failed recursive checks: {failures}"
  return usage

end BRW.Merged.Verifier
