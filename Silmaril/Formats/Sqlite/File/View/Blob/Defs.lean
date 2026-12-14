module

public import Silmaril.Formats.Sqlite.File.View.Materialize.Thms
public import Silmaril.Formats.Bytes.Blob.Defs

/-! The visible bytes of a bounded view. No interpretation of parsed data. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

instance : Blob.Image View := Blob.imageOfBytes (Bytes.data ∘ View.materialize)
instance : Blob.Bytes View := Blob.Bytes.ofFn (Bytes.data ∘ View.materialize)
instance : Blob.DynSized View :=
  ⟨View.length, Blob.DynSized.ofBytes.inhabitedImage,
    fun h => (Blob.DynSized.ofBytes.size_eq h).trans (View.materialize_length _)⟩

theorem View.readBoth_source (v : View) :
    Blob.ReadBoth (Blob.segment ⟨v.start, v.length⟩) v.source v := by
  have h : (Span.mk v.start v.length).Fits (Blob.bytes v.source).size := v.bounded
  rw [Blob.readBoth_segment_iff, Blob.segment?, ite_eq_left h]
  rfl

end Silmaril.Formats.Sqlite.File
