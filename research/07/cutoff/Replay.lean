import Lean
import Lean.Replay

open Lean
def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (IO.userError "Expected one module .olean path")
  Lean.initSearchPath (← Lean.findSysroot)
  let (data, _) ← Lean.readModuleData (System.FilePath.mk file)
  let base ← Lean.importModules data.imports {} (trustLevel := 0)
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  let mut theoremCount := 0
  for ci in data.constants do
    if base.contains ci.name then
      throw (IO.userError s!"Unexpected overlapping declaration: {ci.name}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"Unexpected unsafe or partial declaration: {ci.name}")
    match ci with
    | .axiomInfo _ => throw (IO.userError s!"Unexpected local axiom: {ci.name}")
    | .thmInfo _ => theoremCount := theoremCount + 1
    | _ => pure ()
    localDecls := localDecls.insert ci.name ci
  let checked ← base.replay localDecls
  for (_, ci) in localDecls.toList do
    unless checked.contains ci.name do
      throw (IO.userError s!"Replay did not produce {ci.name}")
    IO.println s!"PASS {ci.name}"
  if theoremCount != 10 then throw (IO.userError s!"Expected 10 theorem declarations, got {theoremCount}")
  IO.println s!"Scoped Lean.Environment.replay: {localDecls.size} kernel declarations including {theoremCount} theorems; no local axiom or omitted proof dependency; imported dependency modules not replayed."
  return 0
