module

public import Silmaril.Machine.X86.SqliteVarint.Thms
public import Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.Length

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate

open Silmaril.X86 Silmaril.X86.SqliteVarint Silmaril.X86.SqliteVarint.Certificate
open Silmaril.Machine.Ghidra Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)

variable {image : List Byte} {ls : List Varint.Instr} {rs : List Rule}

theorem length_sound (ok : Length.check image ls rs = true) (x : UInt64)
    (s : Silmaril.X86.State) (m : Memory) (link : Word)
    (entry : s.rip = 0) (arg : s.read .rdi = x.toBitVec) (sp : s.read .rsp = 8)
    (hl : Linked m link) :
    ∃ fs t, run image link 32 ⟨s, m⟩ = some (fs, t) ∧
      accesses fs = [⟨.load, 8, 8, false⟩] ∧
      t.core.rip = link ∧ t.core.read .rsp = 16 ∧ t.memory = m ∧
      eax t.core = measured x ∧
      VexGhidra.runGhidraLength ls 32 x m = .ok (eax t.core, t.memory) := by
  simp only [Length.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [ok.1]
  obtain ⟨fs, t, a, b, c, d, e, f, g, _⟩ := length_agrees x s m link entry arg sp hl
  refine ⟨fs, t, a, b, c, d, e, f, ?_⟩
  unfold VexGhidra.runGhidraLength
  rw [Length.execution ok.2]
  exact g

end Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate
