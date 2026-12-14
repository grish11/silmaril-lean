module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Defs
import all Silmaril.Formats.Arrow.Writer.Defs

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

open Silmaril.Relational

/-- Select b then y, in reverse footer order. -/
def reversed : Scan.Projection schema := ⟨2, Fin.rev⟩

theorem mixed_binary :
    ∃ rows : Scan.Table schema WholeFile.Value, Ordered.readFile limits source = .ok ⟨schema, rows⟩ ∧
      (Binary.schema reversed).fields = [.node "b" true .binary [], .node "y" true (.wire .int32) []] ∧
      rows.map (Binary.row reversed) = [[none, some (.int32 5)], [some (.binary []), none]] := by
  refine ⟨mixed.denote.rows, mixed.readFile_complete readerFits, ?_, ?_⟩ <;> rfl

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Examples

open Silmaril.Relational
open Arrow.RecursiveSchema.Batch.Writer (Plan Part planWith encode listOffsets)

/-- A separate column exercises opaque octets that cannot denote UTF-8. -/
@[expose] def sourceSchema : Scan.Schema String Kind := ⟨1, fun _ => ("b", .byteArray .optional)⟩

def slots : Scan.Columns sourceSchema Value :=
  ⟨3, fun _ => [none, some Bytes.empty, some (Bytes.ofList [255, 0, 128])], fun _ => rfl⟩

private def smallPlan : Plan :=
  { nodes := #[⟨3, 1⟩], slots := 3, bodyBytes := 32
    parts := #[.validity [none, some (), some ()], .binaryOffsets [0, 0, 3] (by decide),
      .octets [[], [], [255, 0, 128]]]
    bodyExtent := by decide +kernel
    slotExtent := by decide +kernel }

private theorem mask : Arrow.Writer.emitBitmap [none, some (), some ()] = Arrow.Writer.emitWords 1 [6] := by
  change Arrow.Writer.emitWords 1 (Arrow.Writer.bitmapWords [false, true, true]) = _
  rw [Arrow.Writer.bitmapWords.eq_1, Arrow.Writer.bitmapWords.eq_1]
  rfl

private def q := Scan.Projection.id sourceSchema

/-- Feed the actual packed record body and descriptors to the ordinary
Binary binder and column reader. Any rejected stage yields outer none. -/
def readBody : Option (List (Option (List UInt8))) := do
  let input := batch q slots
  let plan ← (planWith Arrow.RecursiveSchema.Binary.Stream.Writer.access {} (schema q) input).toOption
  let record := encode input.rowCount plan
  let (node, buffers) ← (Arrow.Binary.bindBody {} record.metadata record.body).toOption
  let values ← (Arrow.Binary.readColumn {} true node buffers).toOption
  return values.map (Option.map KBytes.toList)

private theorem planned : planWith Arrow.RecursiveSchema.Binary.Stream.Writer.access {} (schema q) (batch q slots) =
    .ok smallPlan := by rfl

theorem opaque_body : readBody = some [none, some [], some [255, 0, 128]] := by
  have parts : smallPlan.parts.toList.map Part.encode =
      [Arrow.Writer.emitWords 1 [6], Arrow.Writer.emitWords 4 [0, 0, 0, 3], Arrow.Writer.emitWords 1 [255, 0, 128]] := by
    simp [smallPlan, Part.encode, listOffsets, mask]
  unfold readBody
  simp only [planned, Except.toOption, bind, Option.bind, encode, parts]
  decide +kernel

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Examples
