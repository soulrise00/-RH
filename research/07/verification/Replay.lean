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
  let mut excluded : NameSet := {}
  for ci in data.constants do
    if base.contains ci.name then
      throw (IO.userError s!"Unexpected overlapping declaration: {ci.name}")
    if ci.isUnsafe || ci.isPartial then
      let allowed := [`RiemannLeanAudit.collapsedDistance._cstage1, `RiemannLeanAudit.collapsedDistance._cstage2, `RiemannLeanAudit.collapsedDistance._rarg._cstage2]
      unless allowed.contains ci.name && ci.isUnsafe && !ci.isPartial do
        throw (IO.userError s!"Unexpected excluded declaration: {ci.name}")
      IO.println s!"Excluded generated compiler helper {ci.name}; dependency exclusion checked below."
      excluded := excluded.insert ci.name
      continue
    match ci with
    | .axiomInfo _ => throw (IO.userError s!"Unexpected local axiom: {ci.name}")
    | .thmInfo _ => theoremCount := theoremCount + 1
    | _ => pure ()
    localDecls := localDecls.insert ci.name ci
  for (_, ci) in localDecls.toList do
    for name in ci.getUsedConstantsAsSet do
      if excluded.contains name then
        throw (IO.userError s!"Kernel declaration {ci.name} uses excluded helper {name}")
  let checked ← base.replay localDecls
  for (_, ci) in localDecls.toList do
    unless checked.contains ci.name do
      throw (IO.userError s!"Replay did not produce {ci.name}")
    IO.println s!"PASS {ci.name}"
  if theoremCount != 4 then throw (IO.userError s!"Expected 4 theorem declarations, got {theoremCount}")
  IO.println s!"Scoped Lean.Environment.replay: {localDecls.size} kernel declarations including {theoremCount} theorems; no local axiom or omitted proof dependency; imported dependency modules not replayed."
  return 0
