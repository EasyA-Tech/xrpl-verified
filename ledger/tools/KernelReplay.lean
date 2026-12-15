import Lean.Replay
import Lean.Util.Path

/- Re-submit every safe declaration from the selected compiled modules
   to a fresh Lean kernel environment initialized with Init and Std. -/
open Lean

/-- Lean 4.19's elaborator lookup can omit generated nested recursors.
    Use the same replay routine for declarations, and compare every
    constructor and recursor directly with the underlying kernel table. -/
def replayModule (group : Std.HashMap Name ConstantInfo) (env : Environment) : IO Environment := do
  let mut todo : NameSet := ∅
  for (k,_) in group.toList do
    todo := todo.insert k
  let (_, st) ← StateRefT'.run (s := ({ env, remaining := todo } : Environment.Replay.State)) do
    ReaderT.run (r := ({ newConstants := group } : Environment.Replay.Context)) do
      Environment.Replay.replayConstants todo
  let kernel := st.env.toKernelEnv
  for (k,entry) in group.toList do
    let some checked := kernel.find? k | throw (IO.userError s!"kernel missing {k}")
    match entry, checked with
    | .ctorInfo x, .ctorInfo y =>
      unless x == y do throw (IO.userError s!"constructor changed {k}")
    | .recInfo x, .recInfo y =>
      unless x == y do throw (IO.userError s!"recursor changed {k}")
    | .recInfo _, _ | .ctorInfo _, _ => throw (IO.userError s!"wrong category {k}")
    | _, _ =>
      unless entry.type == checked.type do throw (IO.userError s!"type changed {k}")
  return Environment.ofKernelEnv kernel

def main (args : List String) : IO Unit := do
  let namesFile :: mods := args | throw (IO.userError "expected theorem list and module names")
  let wanted := (← IO.FS.readFile namesFile).splitOn "\n" |>.filter (!·.isEmpty)
  if mods.isEmpty || wanted.isEmpty then throw (IO.userError "empty selection")
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let imports := mods.toArray.map fun m => ({module := m.toName} : Import)
  let full ← importModules imports {} 0
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut verified := base
  let mut skipped := 0
  let mut found := 0
  for m in full.header.moduleNames, data in full.header.moduleData do
    if mods.contains m.toString then
      found := found + 1
      let mut group : Std.HashMap Name ConstantInfo := {}
      for entry in data.constants do
        let k := entry.name
        if entry.isUnsafe || entry.isPartial then
          skipped := skipped + 1
        else
          if let .axiomInfo _ := entry then throw (IO.userError s!"unexpected new axiom {k}")
          unless (verified.toKernelEnv.find? k).isSome do
            selected := selected.insert k entry
            group := group.insert k entry
      -- Keep the checked kernel state across modules. Each module gets a fresh
      -- elaborator index because Lean's private auxiliary names are module-local.
      verified ← replayModule group verified
  if found != mods.length then throw (IO.userError "module inventory mismatch")
  for (k,_) in selected.toList do
    unless (verified.toKernelEnv.find? k).isSome do throw (IO.userError s!"missing after replay {k}")
  for name in wanted do
    let k := name.toName
    unless selected.contains k do throw (IO.userError s!"theorem not selected {k}")
    let some (.thmInfo _) := verified.toKernelEnv.find? k | throw (IO.userError s!"expected theorem {k}")
  IO.println s!"Kernel replay checked {selected.size} safe declarations in {found} modules including {wanted.length} named theorems. It skipped {skipped} unsafe or partial entries."
