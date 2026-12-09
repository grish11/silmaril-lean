module

public import Silmaril.Machine.BPF.Translation.Defs
import Silmaril.Proofs.Machine.BPF.Translation.Correctness
import Silmaril.Proofs.Machine.BPF.Translation.Checked

public section
namespace Silmaril.Machine.BPF.Translation

variable {H H' K K' σ : Type}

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
theorem emit_correct {n : Nat} {p : List ISA.Classic.Insn} {e : Classic.Env} {h : Classic.Halt}
    (size : p.length ≤ 4096) (ok : p.all supported) (profile : PacketProfile p e)
    (src : Classic.run p.toArray e n {} = .halt h)
    (cfg : Extended.Config) (driver : Extended.Driver H K σ) (w : Extended.World σ) (fuel : Nat)
    (enough : budget n ≤ fuel) :
    (Extended.run cfg (emit p) driver fuel (entry e w)).reason? =
      some (.exit (h.value.setWidth 64)) :=
  Proofs.Machine.BPF.Translation.emit_correct size ok profile src cfg driver w fuel enough

theorem compile_map (p : List ISA.Classic.Insn) (f : H → H') (g : K → K') :
    (compile p).map (List.map (ISA.Extended.Insn.map f g)) = compile p := by
  by_cases ok : accepts p <;> simp [compile, ok, emit_map]

/-- No source termination premise. Checked programs produce a verdict
for every admissible packet, and the compiled program exits with that value. -/
theorem compile_correct {p : List ISA.Classic.Insn} {q : List (ISA.Extended.Insn H K)}
    (compiled : compile p = some q) (e : Classic.Env) (profile : PacketProfile p e)
    (cfg : Extended.Config) (driver : Extended.Driver H K σ) (w : Extended.World σ)
    (fuel : Nat) (enough : budget p.length ≤ fuel) :
    ∃ h, Classic.eval p.toArray e = .halt h ∧
      (Extended.run cfg q driver fuel (entry e w)).reason? = some (.exit (h.value.setWidth 64)) :=
  Proofs.Machine.BPF.Translation.compile_correct compiled e profile cfg driver w fuel enough

open ISA.Extended (Profile Features wellFormed decodeProgram fromBytes)

theorem emit_wellFormed (p : List ISA.Classic.Insn) (pr : Profile) (f : Features)
    (hf : p.any usesPacket → f.packet) :
    (emit p).all (wellFormed pr f) :=
  Proofs.Machine.BPF.Translation.emit_wellFormed p pr f hf

/-- The diagrams include rejection and hold for either target codec profile. -/
theorem compileRaw_commutes (p : List ISA.Classic.Insn) (pr : Profile) :
    (compileRaw (p.map ISA.Classic.encode)).bind (decodeProgram pr (features p)) = compile p :=
  Proofs.Machine.BPF.Translation.compileRaw_commutes p pr

theorem compileBytes_commutes (src dst : ISA.Endian) (p : List ISA.Classic.Insn) (pr : Profile) :
    (compileBytes src dst (ISA.Classic.toBytes src p)).bind (fromBytes dst pr (features p)) =
      compile p :=
  Proofs.Machine.BPF.Translation.compileBytes_commutes src dst p pr

/-- Arbitrary accepted input bytes have strict source and target decodings.
The actual VM runs on those decodings agree for every admissible environment. -/
theorem compileBytes_correct {src dst : ISA.Endian} {bs out : List ISA.Byte}
    (pr : Profile) (hb : compileBytes src dst bs = some out) :
    ∃ p q, ISA.Classic.fromBytes src bs = some p ∧ compile p = some q ∧
      fromBytes dst pr (features p) out = some q ∧
      ∀ (e : Classic.Env), PacketProfile p e →
      ∀ (cfg : Extended.Config) (driver : Extended.Driver ISA.Imm ISA.Extended.KfuncId σ)
        (w : Extended.World σ) (fuel : Nat), budget p.length ≤ fuel →
        ∃ h, Classic.eval p.toArray e = .halt h ∧
          (Extended.run cfg q driver fuel (entry e w)).reason? = some (.exit (h.value.setWidth 64)) := by
  obtain ⟨p, q, hin, hq, hout⟩ := Proofs.Machine.BPF.Translation.compileBytes_spec pr hb
  exact ⟨p, q, hin, hq, hout, compile_correct hq⟩

/-- The source passes the loose socket checker and the emitted bytes run
directly through the extended VM, whose decoder uses the host byte order. -/
theorem runBytes_correct {src : ISA.Endian} {bs out : List ISA.Byte}
    (cfg : Extended.Config) (pr : Profile) (hb : compileBytes src cfg.host bs = some out) :
    ∃ p : List ISA.Classic.Insn, Classic.checkBytes src bs = some p.toArray ∧
      ∀ (e : Classic.Env), PacketProfile p e →
      ∀ (driver : Extended.Driver ISA.Imm ISA.Extended.KfuncId σ)
        (w : Extended.World σ) (fuel : Nat), budget p.length ≤ fuel →
        ∃ h, Classic.eval p.toArray e = .halt h ∧
          (Extended.runBytes cfg pr (features p) out driver fuel (entry e w)).reason? =
            some (.exit (h.value.setWidth 64)) :=
  Proofs.Machine.BPF.Translation.runBytes_correct cfg pr hb

end Silmaril.Machine.BPF.Translation
