import Lean.CoreM
import Lean.Replay
import Lean.Util.CollectAxioms
import LeanExport.Parse

open Lean

private def writeChecked (target : String) (ds : Array ConstantInfo) : IO Unit := do
  let names := ds.map (·.name)
  let data : ModuleData := {
    isModule := false, imports := #[], constNames := names, constants := ds,
    extraConstNames := #[], entries := #[] }
  saveModuleData target `ArenaInput data
  let (written, _) ← readModuleData target
  unless written.imports.isEmpty && written.constNames == names && written.constants == ds do
    throw (IO.userError "serialized declarations differ")

/-- Only for accepted generated examples. Ask Lean for the body's inferred type
    and serialize a second module with that type in the declaration header. -/
private def probe (target source : String) : IO Unit := do
  let parsed ← IO.FS.withFile source .read fun h => LeanExport.parseStream (.ofHandle h)
  let kernel ← (← mkEmptyEnvironment).toKernelEnv.replay parsed.constMap
  let env := Environment.ofKernelEnv kernel
  let some ci := kernel.find? `candidate | throw (IO.userError "missing candidate")
  let some value := ci.value? (allowOpaque := true) | throw (IO.userError "missing candidate body")
  let .ok ty := Kernel.check env {} value | throw (IO.userError "inference failed")
  let .ok true := Kernel.isDefEq env {} ty ci.type | throw (IO.userError "type disagreement")
  let (axs, _) ← (collectAxioms (m := CoreM) `candidate).toIO
    { fileName := source, fileMap := default } { env }
  let inferred ← match ci with
    | .defnInfo d => pure (ConstantInfo.defnInfo {d with type := ty})
    | .thmInfo t => pure (ConstantInfo.thmInfo {t with type := ty})
    | _ => throw (IO.userError "unexpected candidate kind")
  writeChecked target (parsed.constOrder.map fun n =>
    if n == `candidate then inferred else parsed.constMap[n]!)
  IO.println (Json.compress <| Json.mkObj
    [("axioms", toJson (axs.map (·.toString))), ("changed", toJson (ty != ci.type))])

/-- Serialize declarations without installing them into the kernel. For duplicate-name
    cases, parse each declaration separately so the name map cannot merge them. -/
def main (args : List String) : IO Unit := do
  if let ["--probe", target, source] := args then return ← probe target source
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
  writeChecked target ds
  IO.println ds.size
