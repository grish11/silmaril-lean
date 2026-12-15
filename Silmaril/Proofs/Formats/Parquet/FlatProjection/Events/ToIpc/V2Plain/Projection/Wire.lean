module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Thms
public import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Wire

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatProjection.Events

private theorem flat_of_valid {schema : List Footer.SchemaElement} (valid : Footer.FlatInt32Schema schema) :
    FlatSchema schema := by
  obtain ⟨root, leaves, eq, _, _, _, arity, _, distinct, leaf⟩ := valid
  refine ⟨root, leaves, eq, arity, distinct, fun l mem => ?_⟩
  obtain ⟨physical, rest⟩ := leaf l mem
  exact ⟨by rw [physical]; rfl, rest⟩

open FlatColumn.Expanded

private theorem transfer_column {s t : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    {b : FlatColumn.Binding s ⟨name, .int32, layout⟩} {b' : FlatColumn.Binding t ⟨name, .int32, layout⟩}
    {framing : Page.Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {span : Footer.Span}
    {slots : List (Option Int32)} (bytes : t.bytes = s.bytes) (footer : t.footer = s.footer)
    (col : OrderedInt32.Column framing g c span .uncompressed slots layout b) :
    OrderedInt32.Column framing g c span .uncompressed slots layout b' := by
  cases layout <;> simpa only [OrderedInt32.Column, RequiredChunk.CodecChunk, OptionalChunk.CodecChunk,
    bytes, footer, b.leafName, b'.leafName] using col

theorem readAll_int32_of_wire {checked : Checked} {limits : Limits} {ordinals : Array Nat}
    (framed : Footer.Framed limits.primitive.column.snapshot.footer.maxFooterBytes
      checked.snapshot.bytes checked.snapshot.footer)
    (wire : Footer.Wire.Int32MetadataWire
      ⟨Footer.fileBytes checked.snapshot.bytes checked.snapshot.footer.start checked.snapshot.footer.stop,
        limits.primitive.column.snapshot.footer.compact, limits.primitive.column.snapshot.footer.varintMode⟩
      0 (Footer.footerLength checked.snapshot.bytes) checked.snapshot.metadata)
    (valid : Footer.FlatInt32Valid checked.snapshot.footer.start limits.primitive.column.snapshot.maxSchemaDepth
      checked.snapshot.metadata)
    (file : OpenFits limits checked ordinals) (nonempty : 0 < ordinals.size)
    (p : Int32Projection checked limits.primitive.column.column.framing)
    (fits : ∀ j, p.GroupFits limits.primitive.column.column j) :
    readAll limits checked.snapshot.bytes ordinals = .ok ⟨checked.schema, ⟨List.ofFn p.groupBatch, .eos⟩⟩ := by
  obtain ⟨s, opened, bytes, footer, metadata⟩ :=
    Snapshot.check_flat_int32_wire (Failure := Unit) framed wire valid
  have flat := flat_of_valid valid.schema
  -- Only the public file data must coincide. Use the actual snapshot for
  -- every group lookup, irrespective of the reference snapshot's cache.
  clear framed wire valid
  obtain ⟨⟨input, span, md, _, _, _⟩, width, bindings⟩ := checked
  dsimp only at bytes footer metadata
  subst input
  subst span
  subst md
  -- Put the reference bindings in INT32 form so that rebinding leaves
  -- the dependent schema and typed batch payloads definitionally equal.
  obtain ⟨name, layout, binding, selected, slots, witness⟩ := p
  revert name layout slots
  dsimp only
  intro name layout binding selected slots witness fits
  have eq := funext selected
  subst bindings
  let rebind (i : Fin width) : FlatColumn.Binding s ⟨name i, .int32, layout i⟩ :=
    let b := binding i
    ⟨b.columnOrdinal, b.leaf, b.leafAt, b.leafName, b.leafPhysical, b.leafRepetition⟩
  let request : Checked := ⟨s, width, fun i => .int32 (name i) (layout i) (rebind i)⟩
  let projection : Int32Projection request limits.primitive.column.column.framing :=
    ⟨name, layout, rebind, fun _ => rfl, slots, by
      intro i j
      obtain ⟨c, atSpan, pos, col⟩ := witness i j
      exact ⟨c, atSpan, pos, transfer_column (b := binding i) (b' := rebind i) rfl rfl col⟩⟩
  have requestFits : OpenFits limits request ordinals :=
    ⟨file.bytes, file.fields, file.rows, file.groups, file.width, file.order⟩
  exact readAll_int32_of_snapshot (checked := request) (limits := limits)
    opened flat requestFits nonempty projection fits

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Wire
