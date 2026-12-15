module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.WriterDefs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriter.NameThms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody
open Frame.Wire Binary.MultiFnFrame

private theorem maps {F} (hn : NamesFit F) : NamesOk F.generatedNames := by
  simp only [NamesFit, names, nameContentBytes, List.length_append] at hn
  have fn : NameMapOk F.generatedNames.functions := by
    have h : (nameSubBytes 1 F.generatedNames.functions).length < 2 ^ 32 := by omega
    exact MultiFnWriter.direct Convert.funcName 1 1 h
  have ty : NameMapOk F.generatedNames.types := by
    have h : (nameSubBytes 4 F.generatedNames.types).length < 2 ^ 32 := by omega
    exact MultiFnWriter.direct Convert.typeName 2 4 h
  have loc : IndirectMapOk F.generatedNames.locals := by
    have h : (indirectSubBytes 2 F.generatedNames.locals).length < 2 ^ 32 := by omega
    simp only [Frame.generatedNames] at h ⊢
    split at h <;> simp only [*]
    · exact MultiFnWriter.empty_indirect
    · exact MultiFnWriter.indirect Convert.localName _ 2 h
  constructor
  · simpa [MultiFnWriter.empty_direct, Frame.generatedNames] using And.intro fn ty
  · simpa [MultiFnWriter.empty_indirect, Frame.generatedNames] using loc

theorem emit_names {F} (hn : NamesFit F) :
    Binary.Decode.Emits (Binary.nameSection F.generatedNames true) (nameSecBytes (names F)) :=
  emits_nameSection (emits_nameBody rfl (maps hn)) hn

theorem named_longer (F : Frame) (name code) :
    (canonical F name code).length < (named F name code).length := by
  have ne : (names F).isEmpty = false := by
    simp [names, nameContentBytes, Frame.generatedNames, nameSubBytes]
  simp [named, nameSecBytes, ne]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire
