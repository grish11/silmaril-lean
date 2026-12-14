module

import Silmaril.Machine.MemInterface.V2.Sail.Observation.Thms

namespace Silmaril.Machine.MemInterface.V2.Sail.Observation

open Silmaril.Semantics.While (PProgram Program)
open Silmaril.X86.MemoryModel.Tso
open While (Thread)

private def addr (_ : Unit) : BitVec 64 := 0
private def write : PProgram Unit UInt8 PEmpty := .atom (.assign () (.val 1))

-- An empty schedule is a valid prefix of an assignment, but cannot complete it.
example : [] ∈ handler noFenceSC addr Litmus.zeroMem
    (.finitePrefix (fun _ _ => True) (fun zs _ => zs)) write :=
  ⟨[], _, .refl, trivial, rfl⟩

example : [] ∉ handler noFenceSC addr Litmus.zeroMem
    (.complete (fun _ _ => True) (fun zs _ => zs)) write := by
  rintro ⟨_, _, run, _, rfl⟩
  cases run

-- A concrete fixed-signature model of complete, drained no-fence programs.
private def drained : View PEmpty (XState Thread) (List (XEvent Thread)) :=
  .instructions (fun _ s => ∀ t, s.buffer t = []) (fun es _ => es)

private def words : PProgram Unit UInt8 PEmpty → Set (List (XEvent Thread)) :=
  handler noFenceTSO addr (xembed Litmus.zeroMem) drained

example : words = machine noFenceTSO addr (xembed Litmus.zeroMem) drained :=
  handler_eq_machine ..

example : [] ∈ words .skip := ⟨[], _, .refl, fun _ => rfl, rfl⟩

-- Observe all infinite schedules, including ones with only finitely many instructions.
private def streams : View PEmpty Mem (Cslib.ωSequence Tick) :=
  .infinite (fun _ _ => True) (fun zs _ => zs)

example (p : Program Unit UInt8 PEmpty) :
    sequential (handler noFenceSC addr Litmus.zeroMem streams) p =
      sequential (machine noFenceSC addr Litmus.zeroMem streams) p :=
  congrFun (sequential_eq ..) p

end Silmaril.Machine.MemInterface.V2.Sail.Observation
