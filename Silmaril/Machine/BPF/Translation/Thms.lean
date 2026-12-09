module

public import Silmaril.Machine.BPF.Translation.Defs
import Silmaril.Proofs.Machine.BPF.Translation.Correctness

public section
namespace Silmaril.Machine.BPF.Translation

/-- Embedding the emitted instructions commutes with arbitrary identifier maps. -/
theorem emit_map (p : List ISA.Classic.Insn) (f : H → H') (g : K → K') :
    (emit p).map (ISA.Extended.Insn.map f g) = emit p := by
  simp [emit, Function.comp_def, ISA.Extended.Insn.map]

theorem label_step {p : List ISA.Classic.Insn} {pc : Nat} {i : ISA.Classic.Insn}
    (hi : p[pc]? = some i) (n : Nat) :
    let d := span (blocks (p.drop (pc + 1)))
    label p (pc + 1 + n) = label p pc + (lower d i).length + d n :=
  Proofs.Machine.BPF.Translation.label_step hi n

/-- Includes the extra slot for the true arm of a two-way branch. -/
theorem offset_exact (p : List ISA.Classic.Insn) (h : p.length ≤ 4096) (n b : Nat) (hb : b ≤ 1) :
    (BitVec.ofNat 16 (span (blocks p) n + b)).toInt = ↑(span (blocks p) n + b) :=
  Proofs.Machine.BPF.Translation.offset p h n b hb

theorem flat_profile (p : List ISA.Classic.Insn) (packet : Array ISA.Byte) :
    PacketProfile p (flat packet) :=
  fun _ _ _ => ⟨Int.le_refl _, rfl⟩

/-- Every halting classic run is simulated at socket-verdict level,
even when unreachable source instructions would fail the classic checker. -/
theorem emit_correct {p : List ISA.Classic.Insn} {e : Classic.Env} {h : Classic.Halt}
    (size : p.length ≤ 4096) (ok : p.all supported) (profile : PacketProfile p e)
    (src : Classic.run p.toArray e n {} = .halt h)
    (cfg : Extended.Config) (driver : Extended.Driver H K σ) (w : Extended.World σ) (fuel : Nat)
    (enough : budget n ≤ fuel) :
    (Extended.run cfg (emit p) driver fuel (entry e w)).reason? =
      some (.exit (h.value.setWidth 64)) :=
  Proofs.Machine.BPF.Translation.emit_correct size ok profile src cfg driver w fuel enough

end Silmaril.Machine.BPF.Translation
