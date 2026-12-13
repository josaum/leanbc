import Lean.Environment
import LeanExport.Parse

open Lean

/-- Serialize declarations without installing them into the kernel. For duplicate-name
    cases, parse each declaration separately so the name map cannot merge them. -/
def main (args : List String) : IO Unit := do
  let target :: sources := args | throw (IO.userError "expected output and exports")
  let mut ds : Array ConstantInfo := #[]
  for source in sources do
    let parsed ← IO.FS.withFile source .read fun h => LeanExport.parseStream (.ofHandle h)
    if parsed.constOrder.size != parsed.constMap.size ||
        (sources.length > 1 && parsed.constOrder.size != 1) then
      throw (IO.userError "constant count mismatch")
    ds := ds ++ parsed.constOrder.map fun n => parsed.constMap[n]!
  let names := ds.map (·.name)
  if sources.length > 1 && names.toList.eraseDups.length == ds.size then
    throw (IO.userError "expected duplicate names")
  let data : ModuleData := {
    isModule := false, imports := #[], constNames := names, constants := ds,
    extraConstNames := #[], entries := #[] }
  saveModuleData target `ArenaInput data
  let (written, _) ← readModuleData target
  unless written.imports.isEmpty && written.constNames == names && written.constants == ds do
    throw (IO.userError "serialized declarations differ")
  IO.println ds.size
