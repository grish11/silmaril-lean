module

public import Silmaril.Machine.X86.SqliteVarint.Certificate.Defs
public import Silmaril.Machine.X86.SqliteVarint.Thms
import Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.Native

public section

namespace Silmaril.X86.SqliteVarint.Certificate

open Silmaril.Machine.Ghidra Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)

variable {image : List Byte} {ls : List Varint.Instr} {rs : List Rule}

/-- Every choice of packet rules has a witness. Soundness below quantifies over
an independent input list, with no assumption on how it was produced. -/
theorem length_planned (plan : Varint.Instr → Rule) :
    Length.check lengthImage (code.map fun i => Length.edit (plan i) i) (code.map plan) = true := by
  simp only [Length.check, decide_true, Bool.true_and]
  exact Proofs.Machine.X86.SqliteVarint.Certificate.planned code plan

/-- The candidate preserves the whole raw interpreter result at every budget. -/
theorem length_execution (ok : Length.check image ls rs = true) (fuel addr : Nat) (s : Varint.Regs) :
    Varint.execute ls fuel addr s = Varint.execute code fuel addr s :=
  Proofs.Machine.X86.SqliteVarint.Certificate.Length.execution
    (Bool.and_eq_true_iff.mp ok).2 fuel addr s

/-- The submitted bytes and the submitted p-code both run, with a checked native pop. -/
theorem length_sound (ok : Length.check image ls rs = true) (x : UInt64)
    (s : Silmaril.X86.State) (m : Memory) (link : Word)
    (entry : s.rip = 0) (arg : s.read .rdi = x.toBitVec) (sp : s.read .rsp = 8)
    (hl : Linked m link) :
    ∃ fs t, run image link 32 ⟨s, m⟩ = some (fs, t) ∧
      accesses fs = [⟨.load, 8, 8, false⟩] ∧
      t.core.rip = link ∧ t.core.read .rsp = 16 ∧ t.memory = m ∧
      eax t.core = measured x ∧
      VexGhidra.runGhidraLength ls 32 x m = .ok (eax t.core, t.memory) :=
  Proofs.Machine.X86.SqliteVarint.Certificate.length_sound ok x s m link entry arg sp hl

end Silmaril.X86.SqliteVarint.Certificate
