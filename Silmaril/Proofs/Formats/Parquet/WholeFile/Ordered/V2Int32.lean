module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int32.Defs
public import Silmaril.Semantics.Relational.LosslessBridge.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Thms
import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
import Silmaril.Semantics.Relational.Scan.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int32

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int32
open FlatColumn.Expanded FlatProjection.Events

variable {limits : Snapshot.Limits} {framing : Page.Limits}

theorem projectedStream_eq (file : File limits framing) (q : Scan.Projection file.schema)
    (raw : file.Uncompressed q) :
    (file.projection q raw).ipcStream = file.projectedStream q := by
  unfold Int32Projection.ipcStream File.projectedStream
  congr 1
  apply List.ext_getElem
  · erw [List.length_ofFn, List.length_map]
    exact file.ordered.groups.length_eq
  intro j hj hj'
  erw [List.getElem_ofFn, List.getElem_map]
  have bound : j < file.snapshot.metadata.rowGroups.length := by simpa [File.selection] using hj
  have len := (file.ordered.group ⟨j, bound⟩).2.length
  congr 1
  · change _ = (q.project (Value := WholeFile.Value) _).length
    erw [Scan.Projection.length_project]
    exact len.symm
  · apply congrArg List.ofFn
    funext i
    simp only [File.projection, AlignedColumns.ofRows, Scan.Projection.project, List.map_map]
    rfl

private theorem move_column {s t : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    {b : FlatColumn.Binding s ⟨name, .int32, layout⟩} {b' : FlatColumn.Binding t ⟨name, .int32, layout⟩}
    {g : Footer.RowGroup} {c : Footer.ColumnChunk} {span : Footer.Span} {codec : RequiredChunk.ChunkCodec}
    {slots : List (Option Int32)} (bytes : t.bytes = s.bytes) (footer : t.footer = s.footer)
    (col : OrderedInt32.Column framing g c span codec slots layout b) :
    OrderedInt32.Column framing g c span codec slots layout b' := by
  cases layout <;> simpa only [OrderedInt32.Column, RequiredChunk.CodecChunk, OptionalChunk.CodecChunk,
    bytes, footer, b.leafName, b'.leafName] using col

private theorem same_table (a b : File limits framing) (bytes : a.snapshot.bytes = b.snapshot.bytes) :
    a.denote = b.denote := by
  obtain ⟨s, opened, _, sf, sm⟩ := Snapshot.check_flat_int32_wire (Failure := Unit) a.framed a.wire a.validated
  obtain ⟨t, again, _, tf, tm⟩ := Snapshot.check_flat_int32_wire (Failure := Unit) b.framed b.wire b.validated
  rw [bytes, again] at opened
  have eq := Except.ok.inj opened
  subst t
  have footer := sf.symm.trans tf
  have md := sm.symm.trans tm
  have names := a.leaves.schema_order.symm.trans (md ▸ b.leaves.schema_order)
  clear opened again sf tf sm tm
  obtain ⟨s₁, _, _, _, ns, ls, xs, left⟩ := a
  obtain ⟨s₂, _, _, _, ms, rs, ys, right⟩ := b
  dsimp only at bytes footer md names
  subst ms
  -- The two snapshots may use different group caches. Rebind each leaf
  -- on the common public metadata and keep its chunk spans and codecs.
  let rebound : OrderedInt32.Leaves s₁ ns :=
    ⟨rs.nonempty, rs.distinct, by rw [md]; exact rs.schema, rs.layout, fun i =>
      let b := rs.binding i
      ⟨b.columnOrdinal, b.leaf, by rw [md]; exact b.leafAt, b.leafName, b.leafPhysical, b.leafRepetition⟩,
      rs.ordinal⟩
  have groups : List.Forall₂ (OrderedInt32.GroupRows framing rebound) s₁.metadata.rowGroups ys := by
    rw [md]
    apply List.Forall₂.imp _ right.groups
    intro g rows h
    obtain ⟨cs, width, spans, disjoint, cols⟩ := h
    refine ⟨cs, width, spans, disjoint, fun i => ?_⟩
    obtain ⟨c, pos, col⟩ := cols i
    exact ⟨c, pos, move_column (b := rs.binding i) (b' := rebound.binding i) bytes footer col⟩
  have other : OrderedInt32.Ordered framing rebound ys ys.flatten := ⟨left.footer, groups, rfl⟩
  have parts := (left.unique other).1
  have layouts : ls.layout = rs.layout := ls.layouts_eq rebound
  simp only [File.denote, File.schema, parts]
  exact congrArg (fun (layout : Fin ns.length → FlatColumn.Layout) =>
    (⟨⟨ns.length, fun i => (ns[i.val], .int32 (layout i))⟩, ys.flatten⟩ : Scan.Observation String WholeFile.Value))
    layouts

theorem valid_lawful (limits : Snapshot.Limits) (framing : Page.Limits) :
    FormatRelation.Lawful (valid limits framing) := by
  rintro bytes table table' ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
  exact same_table a b (ha.trans hb.symm)

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int32
