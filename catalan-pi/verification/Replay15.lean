import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-! Replay the dependency closure of the listed results into a fresh Lean kernel.
Run as a standalone driver, without importing Catalan15 into this source. -/

open Lean

def targets15 : List Name := [
  `OAI.NumberTheory.Transcendence.LoopD.DQual.assembled,
  `OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled,
  `OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled,
  `Cyclotomic15.dimension, `Cyclotomic15.hasBasis, `Cyclotomic15.ordinary_integrals,
  `Cyclotomic15.holonomy_check, `Cyclotomic15.action_check, `Cyclotomic15.cover_check,
  `Cyclotomic15.transport, `Cyclotomic15.orbitCriterion
]

def dependencies15 (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut work := roots
  let mut cs : Std.HashMap Name ConstantInfo := {}
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if cs.contains n then continue
    let some c := env.find? n | throw (IO.userError s!"Missing declaration {n}")
    if c.isUnsafe || c.isPartial then
      throw (IO.userError s!"Unsafe or partial declaration {n}")
    if let .axiomInfo _ := c then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"Unexpected axiom {n}")
      IO.println s!"Axiom {n}"
    cs := cs.insert n c
    for dep in c.getUsedConstantsAsSet do
      if !cs.contains dep then work := dep :: work
    if let .inductInfo i := c then
      work := i.all ++ i.ctors ++ work
  return cs

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `Catalan15}] {} fun env => do
    let cs ← dependencies15 env targets15
    IO.println s!"Replaying {cs.size} declarations from {targets15.length} targets"
    (← IO.getStdout).flush
    let checked ← (← mkEmptyEnvironment).toKernelEnv.replay cs
    for n in targets15 do
      let some c := checked.find? n | throw (IO.userError s!"Not replayed {n}")
      unless c.type == cs[n]!.type do throw (IO.userError s!"Changed type {n}")
      IO.println s!"Checked {n}"
    IO.println "Replay completed."
