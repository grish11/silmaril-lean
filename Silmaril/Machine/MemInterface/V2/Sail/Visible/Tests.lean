module

import Silmaril.Machine.MemInterface.V2.Sail.Visible.Thms
import Silmaril.Machine.MemInterface.V2.Sail.ByteWhile.Thms
import Silmaril.Semantics.While.Quotation.Defs

namespace Silmaril.Machine.MemInterface.V2.Sail.Visible

open Control
open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread)

-- Apply the visible-word theorem to an arbitrary WHILE tree, requiring
-- completion and buffer drainage, but imposing neither during the run.
example {ι : Type} (addr : ι → BitVec 64)
    (p : Silmaril.Semantics.While.PProgram ι UInt8 X86FenceKind)
    (s u : Mem) (es : List (XEvent Thread)) :
    let code := ByteWhile.parallel (ByteWhile.x86 addr) p
    Runs ((While.program x86Interface).run tso XFlush)
      (code, xembed s) es (.skip, xembed u) ↔
    Runs (While.program x86Interface).schedule code es .skip ∧
      Execution XWeakStep (xembed s) es (xembed u) :=
  tso_execution_iff _ _ _ _ _ _ (.inr fun _ => rfl)

-- With an initially pending write, the empty visible word can change
-- memory even at skip. A plain empty instruction execution cannot.
private def pending : XState Thread := enqueue (xembed Litmus.zeroMem) [] 0 [1]
private def flushed : XState Thread :=
  ⟨writeMem pending.memory 0 [1], Function.update pending.buffer [] []⟩

example : Runs ((While.program x86Interface).run tso XFlush)
    (.skip, pending) [] (.skip, flushed) :=
  (tso_iff ..).mpr
    ⟨⟨[], .refl, rfl⟩, pending, .nil _, .single (.head pending [] 0 [1] [] rfl)⟩

example : ¬ Execution XWeakStep pending [] flushed := by
  generalize eq : flushed = u
  intro h
  cases h
  have := congrArg (fun s : XState Thread => s.memory 0) eq
  contradiction

-- Restriction also works at the projected observation, including the case
-- of an empty word and initially pending writes.
example (p : While.Code noFenceInterface) (s u : XState Thread) (es : List (XEvent Thread)) :
    Runs ((While.program noFenceInterface).run (restrict noFenceToX86 tso) XFlush)
      (p, s) es (.skip, u) ↔
    Runs ((While.program noFenceInterface).map noFenceToX86).schedule p es .skip ∧
      ∃ a, Execution XWeakStep s es a ∧ XFlushes a u := by
  rw [← Program.run_map]
  exact tso_iff ..

open scoped Silmaril.Semantics.While

-- Polling a shared byte is productive: every loop iteration reads again.
private def poll : While.Code x86Interface :=
  ByteWhile.sequential (ByteWhile.x86 (fun (_ : String) => 0))
    (while%[while x = 0 do { skip }] : Silmaril.Semantics.While.Program String UInt8 X86FenceKind)

private def read : XEvent Thread := .load [] 0 [0]
private def zero : ReadResult 1 0 := ⟨fun _ => 0, Fin.elim0⟩

private theorem iteration : Runs (While.program x86Interface).schedule poll [read] poll :=
  ⟨[.silent [], .effect [] read, .silent [], .silent []],
    .stepL rfl (.stepL ⟨_, _, ⟨_, rfl, rfl⟩, .load 1 ⟨readAcc, 0, ()⟩ rfl zero⟩
      (.stepL rfl (.stepL rfl .refl))), rfl⟩

example : Productive ((While.program x86Interface).run sc noEnv)
    ⟨fun _ => (poll, Litmus.zeroMem)⟩ ⟨fun _ => read⟩ :=
  (productive_iff ..).mpr (((sc_instructions _).infinite ..).mpr
    ⟨fun _ => iteration, fun _ => .load _ _ _ _ rfl⟩)

end Silmaril.Machine.MemInterface.V2.Sail.Visible
