module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bytes
import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.CoreThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Targets
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Compile
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Bounds
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Write
import Silmaril.Wasm.Binary.Core.Readback.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

private theorem closed {ns p bs} (h : Arm ns p bs) (g : Cond → StateM (List Cond) Cond) :
    (Conditions.mapInstrsM g bs []).2 = [] := by
  induction h with
  | exit => cbv
  | op a _ _ ih =>
    simp only [Conditions.mapInstrsM]
    cases a <;> exact ih
  | @nest ns q p is bs x z l hq hp iq ip
  | @bare ns q p is bs l hq hp iq ip =>
    simp only [Conditions.mapInstrsM]
    change (Conditions.mapInstrsM g bs (Conditions.mapInstrsM g is []).2).2 = []
    rw [iq, ip]

theorem noConditions {p m} (h : Member p m) : Pipeline.openConds m = [] := by
  obtain ⟨_, _, _, _, h, rfl⟩ := h
  have he := congrArg List.reverse (closed h (fun c => do modify (c :: ·); pure c))
  conv at he => lhs; cbv
  cbv
  exact he

theorem rebuild {text p m} (src : Accepted text p m) (hc : CanWrite p) :
    ∃ o, Rebuilt text p m o := by
  have g : Scoped 1 p := by obtain ⟨_, _, _, _, a, _⟩ := src.member; exact scopedArm a
  have c := compile_member src.member (limits g hc)
  obtain ⟨nm, x, ts, ht, _, _, out⟩ := production src.member
  obtain ⟨plain, named⟩ := writeBoth g hc
  refine ⟨_, src, c, out, rfl, plain.write, plain, fun hn => ?_⟩
  have w := named _ _ _ ht hn
  refine ⟨?_, w⟩
  have parse : frontEnd {} text.toUTF8 = .ok m := by rw [frontEnd, src.bytes]; rfl
  unfold Pipeline.compile
  rw [parse]
  simp [noConditions src.member, out, w.write, Except.mapError, bind, Except.bind]

open Silmaril.Wasm.Binary.Core (decode? Encodes decode?_eq_some_iff' WithinLocalsLimit)

theorem decodeIff (b : ByteArray) (p : Tree) :
    (decode? b).bind recover = some p ↔ Scoped 1 p ∧ Limits p ∧
      count p.layout ≤ 50000 ∧ Encodes b.data.toList (core p) := by
  simp only [Option.bind_eq_some_iff, recover_iff]
  have lim : WithinLocalsLimit (core p) ↔ count p.layout ≤ 50000 := by
    simp [WithinLocalsLimit, core, Silmaril.Wasm.Binary.Core.Decode.maxLocals]
  simp [decode?_eq_some_iff', lim, and_comm, and_left_comm, and_assoc]

theorem fromBytes {b p} (h : (decode? b).bind recover = some p) (hc : CanWrite p) :
    ∃ m o, Rebuilt (render p) p m o ∧ decode? b = some (core p) ∧ decode? (stripped p) = decode? b ∧
      (GuardedLoops.Wire.NamesFit o → (Pipeline.compile {} (render p).toUTF8).toOption.bind decode? = decode? b) := by
  obtain ⟨g, _, lim, _⟩ := (decodeIff ..).mp h
  obtain ⟨c, hd, inv⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := (recover_iff ..).mp inv
  obtain ⟨m, src⟩ := GuardedLoops.Exits.parsed g
  obtain ⟨o, f⟩ := rebuild src hc
  rw [hd]
  refine ⟨m, o, f, rfl, f.encoded.coreRead.mpr lim, fun hn => ?_⟩
  obtain ⟨hw, cert⟩ := f.named hn
  rw [hw]
  exact cert.coreRead.mpr lim

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
