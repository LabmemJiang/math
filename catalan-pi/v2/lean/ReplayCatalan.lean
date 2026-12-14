import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
Standalone verification for the final statements. The three specification
definitions live in a separate Mathlib-only module. Neither module imports
the other. Check the actual proof closure before adding the auxiliary targets.
-/

open Lean

def pairs15 : List (Name × Name) := [
  (`Cyclotomic15.pi_catalan_series, `CatalanSpec.complexPair),
  (`Cyclotomic15.pi_catalan_real, `CatalanSpec.realPair),
  (`Cyclotomic15.catalan_real_transcendental, `CatalanSpec.realTranscendence)
]

def required15 : List Name := [
  `OAI.NumberTheory.Transcendence.LoopD.DQual.assembled,
  `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PiOddIndependent.assembled,
  `Cyclotomic15.transport, `Cyclotomic15.orbitCriterion,
  `Cyclotomic15.Kummer.exists_element, `Cyclotomic15.Nine.detect,
  `Cyclotomic15.Nine.product, `Cyclotomic15.Nine.readout,
  `Cyclotomic15.dilog_I, `Cyclotomic15.Nine.loopA, `Cyclotomic15.Nine.loopB,
  `Cyclotomic15.Nine.produces_motion, `Cyclotomic15.Nine.no_poly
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

/-- Query the kernel table directly. After replay the elaborator's async
constant index is empty, even when the kernel has checked the declarations. -/
def checkStatements15 (env : Kernel.Environment) : IO Unit := do
  for (n, expected) in pairs15 do
    let some (.thmInfo th) := env.find? n | throw (IO.userError s!"Missing theorem {n}")
    let some (.defnInfo spec) := env.find? expected | throw (IO.userError s!"Missing spec {expected}")
    unless th.levelParams.isEmpty && spec.levelParams.isEmpty &&
        Kernel.isDefEqGuarded (.ofKernelEnv env) {} th.type spec.value do
      throw (IO.userError s!"Type mismatch for {n}")
    IO.println s!"Matched {n} against {expected}"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `CatalanSpec}, {module := `CatalanIndependent}] {} fun env => do
    checkStatements15 env.toKernelEnv
    let roots := pairs15.map Prod.fst
    let proof ← dependencies15 env roots
    for n in required15 do
      unless proof.contains n do throw (IO.userError s!"Expected dependency missing {n}")
      IO.println s!"On proof path {n}"
    IO.println s!"Final theorem closure {proof.size} declarations"
    let targets := roots ++ pairs15.map Prod.snd ++ [`Cyclotomic15.Nine.nine, `Cyclotomic15.dimension]
    let cs ← dependencies15 env targets
    IO.println s!"Replaying {cs.size} declarations from {targets.length} targets"
    (← IO.getStdout).flush
    let checked ← (← mkEmptyEnvironment).toKernelEnv.replay cs
    for n in targets ++ required15 do
      let some c := checked.find? n | throw (IO.userError s!"Not replayed {n}")
      unless c.type == cs[n]!.type do throw (IO.userError s!"Changed type {n}")
      IO.println s!"Checked {n}"
    checkStatements15 checked
    IO.println "Replay completed."
