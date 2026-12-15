module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Read.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Read

/-! Agreement of successful chunk reads with independent ordered slot witnesses. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32

variable {ε : Type} {C : PageBody.Checked PageBody.table ε} {limits : ScalarPage.Limits}
  {framing : Page.Limits} {snapshot : Snapshot.Checked} {names : List String}
  {leaves : Leaves snapshot names} {parts : List (List (Row names.length))}
  {rows : List (Row names.length)} {observed : List (Option Int32)}

/-- The footer fixes the reader inputs. The wire witness fixes the parsed
frames, so matching a successful read needs no further header admission. -/
theorem GroupChunks.read_eq {j : Nat} {g : Footer.RowGroup}
    {cs : Fin names.length → RequiredChunk.ChunkCodec} {vs : Fin names.length → List (Option Int32)}
    (h : GroupChunks framing leaves g cs vs) (group : snapshot.groupAt j = some g) (i : Fin names.length)
    (run : readAt C limits framing (leaves.binding i) j = some observed) : observed = vs i := by
  obtain ⟨_, _, cols⟩ := h.columns
  obtain ⟨_, pos, k⟩ := cols i
  exact Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Read.column_read_eq
    k group (by rwa [leaves.ordinal]) run

/-- At any checked ordinal, success yields the entire independently
specified group projection. Scalar limits are arbitrary. Framing limits
must match the byte witnesses. -/
theorem Ordered.read_eq (h : Ordered framing leaves parts rows)
    (j : Fin snapshot.metadata.rowGroups.length) (i : Fin names.length)
    (run : readAt C limits framing (leaves.binding i) j.val = some observed) :
    observed = (parts[j.val]'(h.groups.length_eq ▸ j.isLt)).map (· i) := by
  obtain ⟨group, _, k⟩ := h.group j
  exact k.read_eq group i run

/-- A null at an existing row gives `some none`, a missing row gives `none`. -/
theorem Ordered.read_cell (h : Ordered framing leaves parts rows)
    (j : Fin snapshot.metadata.rowGroups.length) (i : Fin names.length)
    (run : readAt C limits framing (leaves.binding i) j.val = some observed) (r : Nat) :
    observed[r]? = (parts[j.val]'(h.groups.length_eq ▸ j.isLt))[r]?.map (· i) := by
  rw [h.read_eq j i run, List.getElem?_map]

theorem Ordered.read_required (h : Ordered framing leaves parts rows)
    (j : Fin snapshot.metadata.rowGroups.length) (i : Fin names.length) (req : leaves.layout i = .required)
    (run : readAt C limits framing (leaves.binding i) j.val = some observed) :
    ∃ xs : List Int32, observed = xs.map some := by
  obtain ⟨group, _, k⟩ := h.group j
  rw [k.read_eq group i run]
  exact k.required i req

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32
