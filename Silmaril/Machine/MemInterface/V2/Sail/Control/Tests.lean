module

import Silmaril.Machine.MemInterface.V2.Sail.Control.Thms

namespace Silmaril.Machine.MemInterface.V2.Sail.Control

open Silmaril.X86.MemoryModel.Tso V2.X86

private def stopped : Program noFenceInterface Unit Unit :=
  ⟨fun _ _ _ => False, fun _ _ _ _ _ => False⟩

-- A pending store can reach memory after all threads stop.
example (s s' : XState Unit) (h : XFlush s s') :
    (stopped.run (restrict noFenceToX86 tso) XFlush).MTr ((), s) [.env] ((), s') :=
  ((noFence_tso stopped).finite ..).mpr ⟨.stepL rfl .refl, .stepL h .refl⟩

-- Poll a byte until it becomes nonzero. A failed read has no successor.
private inductive Poll : Bool → Unit → (c : Cmd x86Config) → Reply x86Config c → Bool → Prop
  | read (r : ReadResult 1 0) :
      Poll false () (.read 1 0 ⟨readAcc, 0#64, ()⟩) (.ok r) (r.bytes 0 != 0)

private def poll : Program x86Interface Unit Bool := ⟨fun _ _ _ => False, Poll⟩

private def zero : ReadResult 1 0 := ⟨fun _ => 0, Fin.elim0⟩

private def tick : Tick Unit (XEvent Unit) := .effect () (.load () 0 [0])

private theorem repeatRead : poll.schedule.Tr false tick false :=
  ⟨_, _, Poll.read zero, Observes.load 1 ⟨readAcc, 0#64, ()⟩ rfl zero⟩

-- This is a single infinite execution, not separate prefix witnesses.
example : (poll.run sc noEnv).OmegaExecution
    ⟨fun _ => (false, Litmus.zeroMem)⟩ ⟨fun _ => tick⟩ :=
  ((sc_factors poll).infinite ..).mpr
    ⟨fun _ => repeatRead, fun _ => ⟨rfl, .load _ _ _ _ rfl⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.Control
