module

public import Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Thms
public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Thms
import Silmaril.Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Fixture

public section

namespace Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Examples

open Writer.FixedSizeBinary

/-- Heterogeneous names, widths and requiredness in the original order. -/
theorem fields :
    let fs : List Declaration := [⟨"f", true, 3⟩, ⟨"g", false, 7⟩]
    let l : Limits := { fields := 2, metadataBytes := 192 }
    emitSchema l fs = .ok (header fs) ∧ readSchema l (header fs) = .ok (fs, 200) ∧
      emitSchema {l with metadataBytes := 191} fs = .error (.limit .metadataBytes) :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Fixture.fields

/-- A multi-byte width occupies the actual tag-15 type table. Invalid signed widths fail. -/
theorem widths :
    let f : Declaration := ⟨"b", true, 513⟩
    (fragment f).readLE 21 1 = some 15 ∧ (fragment f).readLE 40 4 = some 513 ∧
      emitSchema {} [{f with width := 0}] = .error (.unsupported (.fieldType 15)) ∧
      emitSchema {} [{f with width := 2^31}] = .error (.unsupported (.fieldType 15)) :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Fixture.widths

/-- The masked slot still occupies three bytes. The values descriptor excludes padding. -/
theorem column :
    let f : Declaration := ⟨"f", true, 3⟩
    let xs : List Slot := [some (.ofList [0, 255, 1]), none, some (.ofList [128, 0, 254])]
    let l : Limits := { rows := 3, bodyBytes := 24 }
    Writer.FixedSizeBinary.emit l f xs = some (pieces 3 xs) ∧
      (Writer.packBuffers 0 (pieces 3 xs)).1 = [⟨0, 1⟩, ⟨8, 9⟩] ∧
      (values 3 xs).toList = [0, 255, 1, 0, 0, 0, 128, 0, 254] ∧
      (∀ i (hi : i < xs.length), readSlot f (Writer.emitBitmap xs) (values 3 xs) i = some xs[i]) ∧
      Writer.FixedSizeBinary.emit {l with bodyBytes := 23} f xs = none ∧
      Writer.FixedSizeBinary.emit l {f with nullable := false} xs = none ∧
      Writer.FixedSizeBinary.emit l {f with width := 2} xs = none :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Fixture.column

/-- Nonzero masked octets are immaterial. Truncating the masked slot fails. -/
theorem masked_bytes :
    let f : Declaration := ⟨"b", true, 2⟩
    let bitmap := Writer.emitWords 1 [0]
    readSlot f bitmap (Writer.emitWords 1 [255, 128]) 0 = some none ∧
      readSlot f bitmap (Writer.emitWords 1 [255]) 0 = none :=
  Proofs.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Fixture.masked_bytes

end Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema.Examples
