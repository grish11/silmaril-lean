module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Input.StructPair.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Stages
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Emission

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.StructPair.CompileBack

open Binary.Decode.NumericGroups

/-- The canonical input and the compiled plain payload have identical bytes and
the same certified Core module. Lowering uses the actual parse, including its spans. -/
theorem square (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    ∃ s p n, Stages pre post hs s p n ∧
      ∃ v, Input.ofBytes (typesBytes pre post) = .ok v ∧ v.module = coreModule pre post hs ∧
        v.type = ⟨[], []⟩ := by
  obtain ⟨s, p, n, st⟩ := Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.stages pre post hs
  exact ⟨s, p, n, st, (recovery pre post hs).2.2.2.2⟩

/-- The production decompile/render/parse/compileCore pipeline fixes the exact Core module. -/
theorem pipeline (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    RoundTrip.pipeline (coreModule pre post hs) = .ok (coreModule pre post hs) := by
  obtain ⟨_, _, _, st, _⟩ := square pre post hs
  simp [RoundTrip.pipeline, RoundTrip.sourcePrefix, (conversion pre post hs).1, st.render, st.parse,
    st.core, Except.mapError, bind, Except.bind]

/-- Exactly when the default compiler can emit the named file. Five bytes
encode the section name. The checked payload bound is unchanged. -/
theorem encode_iff {pre post : List Signature} {hs : payloadBound pre post < 2 ^ 32}
    {s : String} {p : Module Loc} {n : Target.Names} (st : Stages pre post hs s p n) (b : ByteArray) :
    Pipeline.compile {} s.toUTF8 = .ok b ↔
    ∃ o, Binary.run (Binary.MultiFnFrame.nameBody n true) = .ok o ∧ o.bytes.size + 5 < 2 ^ 32 ∧
      b.data = (typesBytes pre post).data ++ (Binary.MultiFnFrame.nameSecBytes o.bytes.toList).toArray :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.encode_iff st b

/-- Successful default byte compilation strictly extends the canonical bytes
with custom metadata. The production certified reader recovers the same module. -/
theorem emitted {pre post : List Signature} {hs : payloadBound pre post < 2 ^ 32}
    {s : String} {p : Module Loc} {n : Target.Names} (st : Stages pre post hs s p n)
    {b : ByteArray} (h : Pipeline.compile {} s.toUTF8 = .ok b) :
    (typesBytes pre post).size < b.size ∧
    (∃ tail, Wasm.Binary.Customs tail ∧ b.data.toList = (typesBytes pre post).data.toList ++ tail) ∧
    Wasm.Binary.Core.Module .all b.data.toList (coreModule pre post hs) ∧
    ∃ v, Input.ofBytes b = .ok v ∧ v.module = coreModule pre post hs ∧ v.type = ⟨[], []⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.emitted st h

/-- The default compiler never returns the name-free canonical file for the rendered source. -/
theorem not_exact {pre post : List Signature} {hs : payloadBound pre post < 2 ^ 32}
    {s : String} {p : Module Loc} {n : Target.Names} (st : Stages pre post hs s p n) :
    Pipeline.compile {} s.toUTF8 ≠ .ok (typesBytes pre post) :=
  fun h => Nat.lt_irrefl _ (emitted st h).1

end Silmaril.Wasm.Wax.Full.Decompile.StructPair.CompileBack
