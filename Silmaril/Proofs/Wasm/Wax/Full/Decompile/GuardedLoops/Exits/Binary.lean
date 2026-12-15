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
  | step | exit => cbv
  | before _ _ _ _ ih => simp only [Conditions.mapInstrsM]; exact ih
  | op a _ _ ih =>
    simp only [Conditions.mapInstrsM]
    cases a <;> exact ih
  | @nest ns q p is bs x z l hq hp iq ip
  | @bare ns q p is bs l hq hp iq ip =>
    simp only [Conditions.mapInstrsM]
    change (Conditions.mapInstrsM g bs (Conditions.mapInstrsM g is []).2).2 = []
    rw [iq, ip]

theorem noConditions {p m w} (h : Member p m w) : Pipeline.openConds m = [] := by
  obtain ⟨_, _, _, _, h, rfl⟩ := h
  have he := congrArg List.reverse (closed h (fun c => do modify (c :: ·); pure c))
  conv at he => lhs; cbv
  cases w <;> cbv <;> exact he

theorem rebuild {text p m w} (src : Accepted text p m w) (hc : CanWrite p w) :
    ∃ o, Rebuilt text p m o w := by
  have g : Scoped w.arity p := by obtain ⟨_, _, _, _, a, _⟩ := src.member; exact scopeRoot a
  have c := compile_member src.member (limits g hc)
  obtain ⟨nm, x, ts, ht, _, _, out⟩ := production src.member
  obtain ⟨plain, named⟩ := writeBoth g hc
  refine ⟨_, src, c, out, rfl, plain.write, plain, fun hn => ?_⟩
  have cert := named _ _ _ ht hn
  refine ⟨?_, cert⟩
  have parse : frontEnd {} text.toUTF8 = .ok m := by rw [frontEnd, src.bytes]; rfl
  unfold Pipeline.compile
  rw [parse]
  simp [noConditions src.member, out, cert.write, Except.mapError, bind, Except.bind]

open Silmaril.Wasm.Binary.Core (decode? Encodes decode?_eq_some_iff' WithinLocalsLimit)

theorem wrappedBytes (b : ByteArray) (p : Tree) :
    (decode? b).bind recover = some p ↔ (decode? b).bind recoverRoot = some (.wrapped, p) := by
  simp only [Option.bind_eq_some_iff, recover, read_root_iff]

theorem decodeIff (w : Root) (b : ByteArray) (p : Tree) :
    (decode? b).bind recoverRoot = some (w, p) ↔ Scoped w.arity p ∧ Limits p ∧
      count p.layout ≤ 50000 ∧ Encodes b.data.toList (core p w) := by
  simp only [Option.bind_eq_some_iff, recover_root_iff]
  have lim : WithinLocalsLimit (core p w) ↔ count p.layout ≤ 50000 := by
    simp [WithinLocalsLimit, core, Silmaril.Wasm.Binary.Core.Decode.maxLocals]
  simp [decode?_eq_some_iff', lim, and_comm, and_left_comm, and_assoc]

theorem fromBytes {b w p} (h : (decode? b).bind recoverRoot = some (w, p)) (hc : CanWrite p w) :
    ∃ m o, Rebuilt (render p w) p m o w ∧ decode? b = some (core p w) ∧ decode? (stripped p w) = decode? b ∧
      (GuardedLoops.Wire.NamesFit o → (Pipeline.compile {} (render p w).toUTF8).toOption.bind decode? = decode? b) := by
  obtain ⟨g, _, lim, _⟩ := (decodeIff ..).mp h
  obtain ⟨c, hd, inv⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := (recover_root_iff ..).mp inv
  obtain ⟨m, src⟩ := GuardedLoops.Exits.parsed_root w g
  obtain ⟨o, f⟩ := rebuild src hc
  rw [hd]
  refine ⟨m, o, f, rfl, f.encoded.coreRead.mpr lim, fun hn => ?_⟩
  obtain ⟨hw, cert⟩ := f.named hn
  rw [hw]
  exact cert.coreRead.mpr lim

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
