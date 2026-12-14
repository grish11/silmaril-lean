module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Input.StructPair.Thms
import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Custom
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Names

/-! Characterize default emission, then apply the certified reader to the named binary. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.StructPair
open Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
open Silmaril.Wasm.Wax.Full.Decompile.StructPair.CompileBack
open Binary (Out Enc)
open Binary.MultiFnFrame (nameBody nameSecBytes)

private theorem write_prefix (pre post : List Signature) (names : Target.Names) :
    Binary.output (output pre post names) = (do
      Binary.output { payload := typesModule pre post }
      Binary.nameSection names true) := by
  have h : Binary.nameSection {} true = pure () := rfl
  have he : (typesModule pre post).types ≠ [] := by simp [typesModule, Validate.StructPair.types]
  simp only [typesModule] at he
  simp [Binary.output, output, typesModule, he, h, bind_assoc]

private theorem nonempty (n : Target.Names) (hn : n.types ≠ []) (o : Out)
    (h : Binary.run (nameBody n true) = .ok o) : o.bytes.toList ≠ [] := by
  have := body_nonempty n hn o h
  simpa using this

private theorem suffix (n : Target.Names) (hn : n.types ≠ []) (s t : Out) :
    (Binary.nameSection n true).run s = .ok ((), t) ↔
      ∃ o, Binary.run (nameBody n true) = .ok o ∧ o.bytes.size + 5 < 2 ^ 32 ∧
        t = { s with bytes := s.bytes ++ (nameSecBytes o.bytes.toList).toArray } := by
  change (do
    let o ← Binary.sub (nameBody n true)
    unless o.bytes.isEmpty do Binary.customSection "name" (Binary.bytes o.bytes.toList) : Enc Unit).run s =
      .ok ((), t) ↔ _
  unfold Binary.sub
  cases hb : Binary.run (nameBody n true) with
  | error _ => constructor <;> intro h
               · cases h
               · obtain ⟨_, h, _⟩ := h; cases h
  | ok o =>
    simp only [pure_bind, body_nonempty n hn o hb, Bool.false_eq_true, ↓reduceIte]
    rw [custom_run _ (nonempty n hn o hb)]
    simp

/-- All checks remaining after payload validation and plain emission belong
to the separate name body and its custom-section length. -/
public theorem encode_iff {pre post : List Signature} {hs : payloadBound pre post < 2 ^ 32}
    {s : String} {p : Module Loc} {n : Target.Names} (st : Stages pre post hs s p n) (b : ByteArray) :
    Pipeline.compile {} s.toUTF8 = .ok b ↔
    ∃ o, Binary.run (nameBody n true) = .ok o ∧ o.bytes.size + 5 < 2 ^ 32 ∧
      b.data = (typesBytes pre post).data ++ (nameSecBytes o.bytes.toList).toArray := by
  rw [st.compile]
  have h : Binary.moduleBytes (typesModule pre post) = .ok (typesBytes pre post) := st.plain
  unfold Binary.moduleBytes Binary.outputBytes Binary.run at h
  unfold Binary.outputBytes
  rw [write_prefix, Binary.run, StateT.run_bind]
  cases hp : (Binary.output { payload := typesModule pre post }).run {} with
  | error _ => rw [hp] at h; cases h
  | ok w =>
    rw [hp] at h
    have he : w.2.bytes = (typesBytes pre post).data := congrArg ByteArray.data (Except.ok.inj h)
    simp only [bind, Except.bind]
    constructor
    · intro hw
      cases hz : (Binary.nameSection n true).run w.2 with
      | error _ => rw [hz] at hw; cases hw
      | ok q =>
        rw [hz] at hw
        have hq : q.2.bytes = b.data := congrArg ByteArray.data (Except.ok.inj hw)
        obtain ⟨o, ho, hl, ht⟩ := (suffix n st.named w.2 q.2).mp hz
        exact ⟨o, ho, hl, by rw [← hq, ht, he]⟩
    · rintro ⟨o, ho, hl, hb⟩
      have hz := (suffix n st.named w.2 _).mpr ⟨o, ho, hl, rfl⟩
      rw [hz, he, ← hb]
      rfl

/-- Default compilation retains a nonempty custom suffix. Core ignores it. -/
public theorem emitted {pre post : List Signature} {hs : payloadBound pre post < 2 ^ 32}
    {s : String} {p : Module Loc} {n : Target.Names} (st : Stages pre post hs s p n)
    {b : ByteArray} (h : Pipeline.compile {} s.toUTF8 = .ok b) :
    (typesBytes pre post).size < b.size ∧
    (∃ tail, Wasm.Binary.Customs tail ∧ b.data.toList = (typesBytes pre post).data.toList ++ tail) ∧
    Wasm.Binary.Core.Module .all b.data.toList (coreModule pre post hs) ∧
    ∃ v, Decompile.Input.ofBytes b = .ok v ∧ v.module = coreModule pre post hs ∧ v.type = ⟨[], []⟩ := by
  obtain ⟨o, ho, hl, hb⟩ := (encode_iff st b).mp h
  let cs := nameSecBytes o.bytes.toList
  obtain ⟨hc, hg⟩ := name_tail o.bytes.toList (nonempty n st.named o ho) (by simpa using hl)
  have ht : b.data.toList = (typesBytes pre post).data.toList ++ cs := by simp [hb, cs]
  have hlen := congrArg List.length ht
  have hpos : 0 < cs.length := List.length_pos_iff.mpr hc
  simp only [List.length_append, Array.length_toList] at hlen
  have hgram := ht ▸ append_custom (core_grammar pre post hs) hg
  have hd := Wasm.Binary.Core.Decode.decodeModule_complete hgram (by simp [coreModule])
  have hv := core_valid pre post hs
  obtain ⟨v, hi, hm⟩ := Decompile.Input.ofBytes_complete hd ⟨_, hv⟩
  have longer : (typesBytes pre post).data.size < b.data.size := by omega
  exact ⟨longer, ⟨cs, hg, ht⟩, hgram, v, hi, hm, v.ok.unique (hm.symm ▸ hv)⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
