module

public import Silmaril.Formats.Sqlite.Record.Wire.Defs
public import Silmaril.Formats.Sqlite.Snapshot.Thms
public import Silmaril.Formats.Sqlite.Record.Layout.Thms

/-! Byte identity, sizes and checked subreads of persistent records. -/

public section
namespace Silmaril.Formats.Sqlite.Record

theorem Parsed.readBoth_source (r : Parsed) :
    Blob.ReadBoth (Blob.segment ⟨r.source.start, r.source.length⟩) r.source.source r :=
  (Blob.readBoth_segment_iff _ _ _).mpr ((Blob.readBoth_segment_iff _ _ r.source).mp r.source.readBoth_source)

theorem Column.readBoth_source (c : Column) :
    Blob.ReadBoth (Blob.segment ⟨c.payload.start, c.payload.length⟩) c.payload.source c :=
  (Blob.readBoth_segment_iff _ _ _).mpr ((Blob.readBoth_segment_iff _ _ c.payload).mp c.payload.readBoth_source)

namespace Wire

theorem PayloadSnapshot.size_eq {code : Nat} (s : PayloadSnapshot code) :
    s.data.size = (serialType code).width := by
  by_contra h
  have e := s.accepted
  simp [payload?, h] at e

/-- Install locally when a fixed width is needed. The default measure uses the buffer size. -/
@[instance_reducible] def payloadSized (code : Nat) : Blob.Sized (PayloadSnapshot code) :=
  Blob.Sized.ofBytes _ PayloadSnapshot.size_eq

namespace RecordSnapshot

variable (s : RecordSnapshot)

theorem source_eq : s.value.source = File.View.ofByteArray s.data :=
  (parse?_layout s.accepted).1

theorem bytes_eq : Blob.bytes s.value = s.data := by
  change s.value.source.materialize.data = _
  rw [source_eq]
  simp [File.View.materialize, File.View.ofByteArray, File.View.ofBytes, Bytes.length, ByteArray.extract_zero_size]

theorem valEq : Blob.ValEq s.value s := (Blob.valEq_iff_bytes_eq _ _).2 s.bytes_eq

theorem length_eq : s.value.headerSize +
    (s.value.columns.toList.map fun c => (serialType c.code).width).sum = Blob.byteLength s :=
  (parse?_layout s.accepted).2.1

theorem readBoth_header : Blob.ReadBoth (Blob.segment ⟨0, s.value.headerSize⟩) s s.headerBytes := by
  have h : (Span.mk 0 s.value.headerSize).Fits (Blob.bytes s).size :=
    Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le.intro s.length_eq)
  rw [Blob.readBoth_segment_iff, Blob.segment?, ite_eq_left h]
  simp only [Span.stop, Nat.zero_add]; rfl

variable {i : Nat} {c : Column} (atSlot : s.value.columns.toList[i]? = some c)
include atSlot

theorem column_size : Blob.byteLength c = (serialType c.code).width :=
  ((parse?_layout s.accepted).2.2 i c atSlot).2.2

theorem readBoth_column :
    Blob.ReadBoth (Blob.segment ⟨c.payload.start, (serialType c.code).width⟩) s c := by
  obtain ⟨e, _, w⟩ := (parse?_layout s.accepted).2.2 i c atSlot
  rw [← w, Blob.readBoth_segment_iff, show Blob.bytes s = Blob.bytes c.payload.source from congrArg Bytes.data e.symm]
  exact (Blob.readBoth_segment_iff _ _ _).mp c.readBoth_source

end RecordSnapshot
end Wire
end Silmaril.Formats.Sqlite.Record
