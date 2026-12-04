import Lean

open Lean

namespace ProofDependencies

def isLibraryModule (n : Name) : Bool :=
  [`Init, `Lean, `Std, `Lake, `Mathlib, `Batteries, `Qq, `Aesop, `Plausible,
    `LeanSearchClient, `ProofWidgets, `ImportGraph, `Cli].contains n.getRoot

def record (moduleName name : Name) (info : ConstantInfo) : CoreM Json := do
  let mut parent := name
  let mut source := none
  while !parent.isAnonymous && source.isNone do
    source ← findDeclarationRanges? parent
    if source.isNone then parent := parent.getPrefix
  let startLine := source.map (fun r => r.range.pos.line)
  let endLine := source.map (fun r => r.range.endPos.line)
  return Json.mkObj [("module", toJson moduleName.toString), ("name", toJson name.toString),
    ("owner", toJson parent.toString), ("start", toJson startLine), ("end", toJson endLine),
    ("axiom", toJson info.isAxiom), ("dependencies", toJson (info.getUsedConstantsAsSet.toList.map Name.toString))]

def collect (root : Name) : CoreM (Array Json) := do
  let env ← getEnv
  let mut pending := [root]
  let mut seen : NameSet := {}
  let mut result := #[]
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | throwError "no source module for {name}"
    let modName := env.header.moduleNames[idx.toNat]!
    if isLibraryModule modName then continue
    let some info := env.find? name | throwError "missing declaration {name}"
    result := result.push (← record modName name info)
    pending := info.getUsedConstantsAsSet.toList ++ pending
  return result

end ProofDependencies

unsafe def main (args : List String) : IO UInt32 := do
  let [moduleText, theoremText, output] := args | throw (IO.userError "expected module, theorem, output path")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := moduleText.toName }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "dependencies", fileMap := FileMap.ofString "" }
  let (records, _) ← (ProofDependencies.collect theoremText.toName).toIO ctx { env := env }
  IO.FS.writeFile output (records.foldl (fun acc j => acc ++ j.compress ++ "\n") "")
  IO.println s!"Recorded {records.size} project constants."
  return 0
