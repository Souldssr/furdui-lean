import Lean

/- List the names already supplied by the pinned mathlib installation. -/
open Lean

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected a name-list output path")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Mathlib}] {} (leakEnv := true)
  let f ← IO.FS.Handle.mk path .write
  env.constants.forM fun n _ => do f.putStrLn (n.toString false)
  f.flush
  IO.println "Recorded mathlib declarations."
