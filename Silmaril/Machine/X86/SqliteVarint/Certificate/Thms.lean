module

public import Silmaril.Machine.X86.SqliteVarint.Certificate.Defs
public import Silmaril.Machine.X86.SqliteVarint.Certificate.Variants
public import Silmaril.Machine.X86.SqliteVarint.Short.Thms
import Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.Native
import Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.Variants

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

variable {ci : List Byte} {cs : List Codec.Instr} {cr : List Rule}
  {s : Codec.State} {x : UInt64} {m : Memory}

theorem codec_planned (plan : Codec.Instr → Rule) :
    CodecIR.check codecImage (Codec.code.map fun i => CodecIR.edit (plan i) i)
      (Codec.code.map plan) = true := by
  simp only [CodecIR.check, decide_true, Bool.true_and]
  exact Proofs.Machine.X86.SqliteVarint.Certificate.planned Codec.code plan

/-- IR-to-IR equality includes faults and all registers. Native comparisons
below are scoped to successful calls and the observations in Reports. -/
theorem codec_execution (ok : CodecIR.check ci cs cr = true)
    (l : Codec.Layout) (fuel addr : Nat) (r : Codec.Regs) (s : Codec.State) :
    Codec.execute cs l fuel addr r s = Codec.execute Codec.code l fuel addr r s :=
  Proofs.Machine.X86.SqliteVarint.Certificate.CodecIR.execution
    (Bool.and_eq_true_iff.mp ok).2 l fuel addr r s

/-- The image identity binds the native run in Reports. The second run
invokes the submitted instructions directly, bypassing exact-profile decode. -/
theorem put_sound (ok : CodecIR.check ci cs cr = true) (h : Ready (.put x) s) (rep : Represents s m) :
    ci = codecImage ∧ ∃ n t u, Reports (.put x) s m n t u ∧
      Codec.invoke cs .put layout x s 16 = .ok (n, t) :=
  Proofs.Machine.X86.SqliteVarint.Certificate.put_sound ok h rep

theorem get_sound (ok : CodecIR.check ci cs cr = true) (h : Ready .get s) (rep : Represents s m) :
    ci = codecImage ∧ ∃ n t u, Reports .get s m n t u ∧
      Codec.invoke cs .get layout 0 s 16 = .ok (n, t) :=
  Proofs.Machine.X86.SqliteVarint.Certificate.get_sound ok h rep

theorem length_pinned :
    Length.check lengthImage Varint.code (List.replicate Varint.code.length {}) = true := by
  simp only [Length.check, decide_true, Bool.true_and]
  exact Proofs.Machine.X86.SqliteVarint.Certificate.unchanged (by simp [Length.edit]) _

theorem codec_pinned :
    CodecIR.check codecImage Codec.code (List.replicate Codec.code.length {}) = true := by
  simp only [CodecIR.check, decide_true, Bool.true_and]
  exact Proofs.Machine.X86.SqliteVarint.Certificate.unchanged (by simp [CodecIR.edit]) _

/-- Independently written live branch and store packets, for any positive displacement. -/
theorem length_variant (k : Nat) :
    Length.check lengthImage (Variants.length k) (Variants.lengthCert k) = true ∧
      Variants.length k ≠ Varint.code :=
  Proofs.Machine.X86.SqliteVarint.Certificate.length_variant k

theorem codec_variant (k : Nat) :
    CodecIR.check codecImage (Variants.codec k) (Variants.codecCert k) = true ∧
      Variants.codec k ≠ Codec.code :=
  Proofs.Machine.X86.SqliteVarint.Certificate.codec_variant k

open Monotonicity VexGhidra

variable (hl : Length.check image ls rs = true) (hc : CodecIR.check ci cs cr = true)
  {p q : Program Short.Call}
include hl hc

theorem equivalent : Equivalent (runs (ghidraBridgeMachine ls cs 32 16)) :=
  Proofs.Machine.X86.SqliteVarint.Certificate.equivalent hl hc

/-- Each complete candidate outcome replays from this very RAM, and conversely. -/
theorem threaded_iff (h : Scoped p s) (rep : Represents s m) (y : Monotonicity.Outcome) :
    runs (ghidraBridgeMachine ls cs 32 16) p s layout y ↔
      ∃ ns t u, y = .ok (ns, t) ∧ Threads p s m ns t u ∧ Represents t u :=
  (equivalent hl hc p s h y).symm.trans (threaded h rep y)

/-- At least one complete outcome exists on every admitted, backed input. -/
theorem progress (h : Scoped p s) (rep : Represents s m) :
    ∃ ns t u, runs (ghidraBridgeMachine ls cs 32 16) p s layout (.ok (ns, t)) ∧
      Threads p s m ns t u ∧ Represents t u ∧ Framed layout s t := by
  obtain ⟨ns, t, u, ht, hu, hf⟩ := completed h rep
  exact ⟨ns, t, u, (threaded_iff hl hc h rep _).2 ⟨ns, t, u, rfl, ht, hu⟩, ht, hu, hf⟩

theorem order_iff (hp : Supported p) (hq : Supported q) :
    RefinesOn common (runs native p) (runs native q) ↔
      RefinesOn common (runs (ghidraBridgeMachine ls cs 32 16) p)
        (runs (ghidraBridgeMachine ls cs 32 16) q) :=
  common_order (equivalent hl hc) hp hq

/-- When the checked converters accept these candidates, their actual VEX
output and return to p-code implement the same scoped program semantics. -/
theorem converted {lv cv : List Vex.Raw.Block} {lg : List LengthBlockPacket} {cg : List CodecBlockPacket}
    (l₁ : ghidraLengthToVex ls = .ok lv) (c₁ : ghidraCodecToVex cs = .ok cv)
    (l₂ : vexToGhidraLengthPackets lv = .ok lg) (c₂ : vexToGhidraCodecPackets cv = .ok cg) :
    Equivalent (runs (vexBridgeMachine lv cv 32 16)) ∧
      Equivalent (runs (ghidraBridgeMachine (lengthPacketsToInstrs lg) (codecPacketsToInstrs cg) 33 17)) :=
  Proofs.Machine.X86.SqliteVarint.Certificate.converted hl hc l₁ c₁ l₂ c₂

end Silmaril.X86.SqliteVarint.Certificate
