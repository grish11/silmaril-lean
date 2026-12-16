module

public import Silmaril.Formats.Sqlite.Record.Row.Defs
public import Silmaril.Formats.Sqlite.Record.Wire.Thms
public import Silmaril.Formats.Sqlite.Record.Raw.Projection.Thms
public import Silmaril.Prelude.SQLite.Views.Thms

/-! Agreement between storage-class projections and the existing record reader. -/

public section
namespace Silmaril.Formats.Sqlite.Record

theorem RawValue.toResult_blob? (enc : SQLite.Relational.TextEncoding) (v : RawValue) :
    Blob.toBlob? (v.toResult enc) = Blob.toBlob? v := by
  change Row.storedBlob? (v.toResult enc) = v.blob?
  cases v <;> try rfl
  simp only [toResult, SQLite.Relational.SqlValue.ofRealBits]; split <;> rfl

namespace Row

variable (enc : File.TextEncoding) (s : Wire.RecordSnapshot)

theorem decoded?_eq_raw (data : ByteArray) :
    decoded? enc data = (raw? data).bind fun xs =>
      (xs.toList.mapM (RawValue.toValue? enc)).map List.toArray :=
  (decodeRaw?_projection enc ⟨data⟩).symm

theorem raw?_data : raw? s.data = s.value.rawValues? := by
  change (Wire.record? s.data).bind _ = _
  rw [s.accepted]; rfl

theorem decoded?_data : decoded? enc s.data = s.value.values? enc := by
  change (Wire.record? s.data).bind _ = _
  rw [s.accepted]; rfl

theorem reads_values (xs : List Value) :
    Sources.Reads (values? enc) s xs ↔ (s.value.values? enc).map Array.toList = some xs := by
  rw [Sources.reads_iff, show Blob.bytes s = s.data from rfl, values?, decoded?_data]

theorem reads_result (encoding : SQLite.Relational.TextEncoding) (xs : List SQLite.Relational.SqlValue) :
    Sources.Reads (result? encoding) s xs ↔
      (s.value.rawValues?.map fun vs => vs.toList.map (RawValue.toResult encoding)) = some xs := by
  rw [Sources.reads_iff, show Blob.bytes s = s.data from rfl, result?, raw?_data]

end Row
end Silmaril.Formats.Sqlite.Record
