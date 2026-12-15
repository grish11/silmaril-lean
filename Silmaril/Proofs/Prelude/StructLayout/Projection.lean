module

public import Silmaril.Prelude.StructLayout.Projection.Defs
public import Silmaril.Prelude.StructLayout.Builder.Thms

namespace Silmaril.Proofs.Prelude.StructLayout

open Silmaril.StructLayout
open OffsetSet.Placement (Row)

variable {S T : Type} {m : Mode} (L : Schema S m) (x : m.Input S)

public theorem padding_of_one (h : ∀ f ∈ L.fields, f.align = 1) :
    (L.planAt x).padding L.tailPad = [] := by
  have eq : (L.planAt x).fields = (L.fields.map (·.size x)).map OffsetSet.Placement.Field.packed := by
    rw [L.geometry, List.map_map]
    apply List.map_congr_left
    intro f hf
    simp [Field.placement, OffsetSet.Placement.Field.packed, h f hf]
  rw [ABI.Plan.padding, eq, OffsetSet.Placement.padding_packed]

private theorem row_at (i : L.Index) (hi : i.val < (L.planAt x).rows.length) :
    (L.planAt x).rows[i.val] = (i, L.row x i) := by
  refine Prod.ext ?_ rfl
  have h := List.getElem_of_eq (L.row_tags x) (i := i.val) (by simpa only [List.length_map] using hi)
  rw [List.getElem_map, List.getElem_finRange] at h
  exact h

public theorem row_iff (i : L.Index) (r : Row) :
    (i, r) ∈ (L.planAt x).rows ↔ r = L.row x i := by
  constructor
  · intro h
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem h
    let k : L.Index := ⟨j, by simpa [L.rows_length] using hj⟩
    obtain ⟨e, er⟩ := Prod.mk.inj ((row_at L x k hj).symm.trans eq)
    rw [← e, er]
  · rintro rfl
    have hi : i.val < (L.planAt x).rows.length := by rw [L.rows_length]; exact i.isLt
    rw [← row_at L x i hi]
    exact List.getElem_mem hi

variable {L} {get : S → T} [Blob.Image T] [Representative T] (g : Getter L get)

public theorem project {s : S} {b : Blob} (h : L.Valid s b) :
    ∃ a, (Blob.segment (g.span s)).At b a ∧ Blob.IsImage (get s) a := by
  obtain ⟨a, cut, ha⟩ := h.2 g.index _ ((row_iff L (m.input s) _ _).mpr rfl)
  exact ⟨a, (Blob.segment_at _ _ _).mpr cut, (g.valid_iff s a).mp ha⟩

public theorem segment_bytes [Blob.Bytes T] {s : S} {b : ByteArray}
    (h : L.Valid s (Blob.ofBytes b)) : Blob.segment? (g.span s) b = some (Blob.bytes (get s)) := by
  obtain ⟨a, cut, ha⟩ := project g h
  rw [(Blob.Bytes.spec (get s)).only ha] at cut
  simpa only [Blob.segment_at, Blob.out_ofBytes] using cut

public theorem readBoth [BlobLike T] (s : S) :
    Blob.ReadBoth (Blob.segment (g.span s)) (Full.mk (L := L) s) (get s) := by
  refine ⟨fun _ h => ?_, ⟨⟨_, L.encode_valid s⟩⟩⟩
  obtain ⟨a, cut, ha⟩ := project g h
  have hc := Canon.image (V := Blob) (get s)
  exact ⟨a, cut, (hc.only ha).symm ▸ hc⟩

end Silmaril.Proofs.Prelude.StructLayout
