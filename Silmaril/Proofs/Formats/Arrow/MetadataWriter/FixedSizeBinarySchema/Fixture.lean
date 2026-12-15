module

public import Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Thms
public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Thms

namespace Silmaril.Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Fixture

open Silmaril.Formats Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary

public theorem fields :
    let fs : List Declaration := [⟨"f", true, 3⟩, ⟨"g", false, 7⟩]
    let l : Limits := { fields := 2, metadataBytes := 192 }
    emitSchema l fs = .ok (header fs) ∧ readSchema l (header fs) = .ok (fs, 200) ∧
      emitSchema {l with metadataBytes := 191} fs = .error (.limit .metadataBytes) := by
  let fs : List Declaration := [⟨"f", true, 3⟩, ⟨"g", false, 7⟩]
  let l : Limits := { fields := 2, metadataBytes := 192 }
  have size : schemaSize fs = 192 := by decide +kernel
  have ok : SchemaBounds l fs := ⟨by decide, by decide, by rw [size]; decide, by rw [size]⟩
  have read := read_schema_at ok (header_wf fs) .self
  rw [size] at read
  refine ⟨emit_schema ok, read, ?_⟩
  change emitSchema {l with metadataBytes := 191} fs = _
  simp [emitSchema, size, l, fs, bind, Except.bind]
  rfl

public theorem widths :
    let f : Declaration := ⟨"b", true, 513⟩
    (fragment f).readLE 21 1 = some 15 ∧ (fragment f).readLE 40 4 = some 513 ∧
      emitSchema {} [{f with width := 0}] = .error (.unsupported (.fieldType 15)) ∧
      emitSchema {} [{f with width := 2^31}] = .error (.unsupported (.fieldType 15)) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals rfl

public theorem column :
    let f : Declaration := ⟨"f", true, 3⟩
    let xs : List Slot := [some (.ofList [0, 255, 1]), none, some (.ofList [128, 0, 254])]
    let l : Limits := { rows := 3, bodyBytes := 24 }
    Writer.FixedSizeBinary.emit l f xs = some (pieces 3 xs) ∧
      (Writer.packBuffers 0 (pieces 3 xs)).1 = [⟨0, 1⟩, ⟨8, 9⟩] ∧
      (values 3 xs).toList = [0, 255, 1, 0, 0, 0, 128, 0, 254] ∧
      (∀ i (hi : i < xs.length), readSlot f (Writer.emitBitmap xs) (values 3 xs) i = some xs[i]) ∧
      Writer.FixedSizeBinary.emit {l with bodyBytes := 23} f xs = none ∧
      Writer.FixedSizeBinary.emit l {f with nullable := false} xs = none ∧
      Writer.FixedSizeBinary.emit l {f with width := 2} xs = none := by
  let f : Declaration := ⟨"f", true, 3⟩
  let xs : List Slot := [some (.ofList [0, 255, 1]), none, some (.ofList [128, 0, 254])]
  let l : Limits := { rows := 3, bodyBytes := 24 }
  have ok : Admitted l f xs := by decide +kernel
  have shape := ok.2.2.2.2.2
  refine ⟨emit_iff.mpr ⟨ok, rfl⟩, ((packed shape).1.trans (by decide +kernel)), ?_, read_slot ok.1 shape, ?_, ?_, ?_⟩
  · rw [values, Writer.emitBytes_bytes]
    simp [physical]
  all_goals rfl

public theorem masked_bytes :
    let f : Declaration := ⟨"b", true, 2⟩
    let bitmap := Writer.emitWords 1 [0]
    readSlot f bitmap (Writer.emitWords 1 [255, 128]) 0 = some none ∧
      readSlot f bitmap (Writer.emitWords 1 [255]) 0 = none := by
  constructor
  · exact masked (by decide) rfl (Writer.emitWords_wf _ _) (Writer.emitWords_wf _ _)
      (by decide +kernel) (by decide +kernel)
  · exact short_slot (by decide +kernel)

end Silmaril.Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Fixture
