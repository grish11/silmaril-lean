module

public import Silmaril.Prelude.StructLayout.Projection.Defs
public import Silmaril.Prelude.StructLayout.Builder.Thms
import Silmaril.Proofs.Prelude.StructLayout.Projection

/-! # Projection from all full images and from the chosen encoding -/

@[expose] public section

namespace Silmaril.StructLayout

variable {S T : Type} {m : Mode} (L : Schema S m) (x : m.Input S)

theorem Schema.padding_of_one (h : ∀ f ∈ L.fields, f.align = 1) :
    (L.planAt x).padding L.tailPad = [] :=
  Proofs.Prelude.StructLayout.padding_of_one L x h

theorem Schema.row_iff (i : L.Index) (r : OffsetSet.Placement.Row) :
    (i, r) ∈ (L.planAt x).rows ↔ r = L.row x i :=
  Proofs.Prelude.StructLayout.row_iff L x i r

theorem Schema.row_mem (i : L.Index) : (i, L.row x i) ∈ (L.planAt x).rows :=
  (L.row_iff x i _).mpr rfl

theorem Schema.row_length (i : L.Index) : (L.row x i).span.length = (L.field i).size x :=
  congrArg OffsetSet.Placement.Field.size (L.row_field (L.row_mem x i))

namespace Getter

variable {L} {get : S → T} [Blob.Image T] [Representative T] (g : Getter L get)

theorem project {s : S} {b : Blob} (h : L.Valid s b) :
    ∃ a, (Blob.segment (g.span s)).At b a ∧ Blob.IsImage (get s) a :=
  Proofs.Prelude.StructLayout.project g h

/-- With unique field images, every full image gives the same result. -/
theorem readBoth [BlobLike T] (s : S) :
    Blob.ReadBoth (Blob.segment (g.span s)) (Full.mk (L := L) s) (get s) :=
  Proofs.Prelude.StructLayout.readBoth g s

theorem segment_bytes [Blob.Bytes T] {s : S} {b : ByteArray}
    (h : L.Valid s (Blob.ofBytes b)) : Blob.segment? (g.span s) b = some (Blob.bytes (get s)) :=
  Proofs.Prelude.StructLayout.segment_bytes g h

/-- The chosen bytes commute with projection even for a multivalued field. -/
theorem encode_segment (s : S) :
    Blob.segment? (g.span s) (L.encode s) = some (Representative.encode (get s)) :=
  ((L.encode_spec s).2.1 _ _ (L.row_mem _ g.index)).trans (congrArg some (g.encode_eq s))

theorem decode_of_segment (c : Blob.Codec T) [Blob.Decoder c] {s : S} {b : ByteArray}
    (h : Blob.segment? (g.span s) b = some (c.encode (get s))) :
    g.decode? (m.input s) c b = some (get s) := by
  change (Blob.segment? (g.span s) b).bind _ = _
  rw [h, Option.bind_some, Blob.Decoder.roundtrip]

theorem decode_encode (s : S) (c : Blob.Codec T) [Blob.Decoder c]
    (hc : c.encode = Representative.encode) :
    g.decode? (m.input s) c (L.encode s) = some (get s) :=
  g.decode_of_segment c (by rw [hc, g.encode_segment])

theorem decode_valid [Blob.Bytes T] (c : Blob.Codec T) [Blob.Decoder c]
    (hc : c.encode = Blob.bytes) {s : S} {b : ByteArray} (h : L.Valid s (Blob.ofBytes b)) :
    g.decode? (m.input s) c b = some (get s) :=
  g.decode_of_segment c (by rw [hc, g.segment_bytes h])

end Getter
end Silmaril.StructLayout
