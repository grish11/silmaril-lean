module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Defs
import Silmaril.Formats.Parquet.Snapshot.Footer.Wire.Thms
import Silmaril.Formats.Parquet.Footer.Validation.FlatInt32.Thms
import Silmaril.Formats.ThriftCompact.Wire.Indexed.Thms
import Silmaril.Formats.ThriftCompact.Wire.Collection.Thms
import all Silmaril.Formats.ThriftCompact.Traversal.Defs
import all Silmaril.Formats.Parquet.Footer.ColumnOrder.Defs
import all Silmaril.Formats.Parquet.Footer.NestedLeaf.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open
open ThriftCompact ThriftCompact.Wire Traversal
open Footer.ColumnOrder (Item readItem)

variable {limits : Int32ByteArrayGroup.Limits} {file : File limits}

public theorem snapshot_complete (file : File limits) :
    ∃ s, Snapshot.checkRecursive limits.snapshot file.bytes = .ok s ∧
      s.bytes = file.bytes ∧ s.footer = file.footer ∧ s.metadata = file.metadata := by
  obtain ⟨s, checked, bytes, span, md⟩ :=
    Snapshot.check_flat_typed_wire (Failure := Unit) file.framed file.wire file.validated
  have parse := Snapshot.check_footer checked
  rw [span, md] at parse
  have valid := Footer.validate_flat_typed file.validated
  refine ⟨s, ?_, bytes, span, md⟩
  simpa only [Snapshot.checkRecursive, Snapshot.check, parse, valid, Except.mapError,
    bind, Except.bind, pure, Except.pure, Except.ok.injEq] using checked

private theorem items {r : Traversal.Reader} {depth offset : Nat} {bytes suffix : List UInt8}
    {indices : List (List Field)} (budget : r.limits.maxDepth = depth)
    (wire : IndexedStructsWire r.mode r.limits depth offset bytes indices)
    (pos : r.source.toList.drop offset = bytes ++ suffix) (acc : List Item) :
    ∃ rest, readList.go (readItem r) indices.length acc offset = .ok (acc.reverse ++ rest, offset + bytes.length) ∧
      rest.map Item.fields = indices := by
  induction indices generalizing depth offset bytes acc with
  | nil => cases wire; exact ⟨[], by simp [readList.go], rfl⟩
  | cons fields more ih =>
    cases wire with
    | @cons d _ first _ tail _ head count next =>
      rw [List.append_assoc] at pos
      have parsed := readStruct_indexed budget head count pos
      let item : Item := ⟨offset, offset + first.length, fields⟩
      have step : readItem r offset = .ok (item, offset + first.length) := by
        simp [readItem, parsed, Except.map, Except.mapError, item]
      have atNext : r.source.toList.drop (offset + first.length) = tail ++ suffix := by
        rw [← List.drop_drop, pos, List.drop_left]
      obtain ⟨rest, walk, order⟩ := ih budget next atNext (item :: acc)
      refine ⟨item :: rest, ?_, by simp [item, order]⟩
      simp [readList.go, step, bind, Except.bind, walk, Nat.add_assoc]

public theorem readItems_complete {s : Snapshot.Checked}
    (bytes : s.bytes = file.bytes) (span : s.footer = file.footer) (plain : UnannotatedSchema file) :
    ∃ container raw, Footer.NestedLeaf.readItems limits.snapshot.footer s = .ok (container, raw) ∧
      raw.length = file.metadata.schema.length ∧
      ∀ item ∈ raw, item.fields.all (fun f => f.id != 6 && f.id != 10) = true := by
  let r := Footer.ColumnOrder.footerReader limits.snapshot.footer s
  unfold UnannotatedSchema at plain
  rw [← bytes, ← span] at plain
  obtain ⟨d, spans, start, stop, nesting, index, count, unique, wire⟩ := plain
  change IndexedFieldsWire r.mode r.limits d 0 0 r.source.toList spans at index
  have outer : readStruct r 0 = .ok (spans, r.source.length) := by
    simpa only [Nat.zero_add, Bytes.length_toList] using
      readStruct_indexed (reader := r) (suffix := []) nesting index count (by simp)
  let field : Field := ⟨2, .payload .list, start, stop⟩
  have found : Footer.ColumnOrder.field? spans 2 = .ok (some field) := by
    simp [Footer.ColumnOrder.field?, unique, field]
  change Footer.Wire.StructListWire r _ _ _ _ at wire
  obtain ⟨header, body, rest, indices, head, cap, chain, bare, pos, endAt⟩ := wire
  rw [List.append_assoc] at pos
  have hdr := readCollectionHeader_wire head cap pos
  have atBody : r.source.toList.drop (start + header.length) = body ++ rest := by
    rw [← List.drop_drop, pos, List.drop_left]
  obtain ⟨raw, walk, order⟩ := items rfl chain atBody []
  have list : Footer.ColumnOrder.readStructList r field = .ok raw := by
    simp [Footer.ColumnOrder.readStructList, field, readList, Traversal.compact, hdr, walk, endAt,
      Except.mapError, bind, Except.bind, pure, Except.pure]
  have fits : s.footer.stop - s.footer.start ≤ limits.snapshot.footer.maxFooterBytes := by
    rw [span, file.framed.width]
    exact file.framed.cap
  rw [← order] at bare
  refine ⟨field, raw, ?_, by simpa using bare.length_eq, ?_⟩
  · unfold Footer.NestedLeaf.readItems
    simp only [Nat.not_lt.mpr fits, show Footer.ColumnOrder.footerReader limits.snapshot.footer s = r from rfl,
      outer, found, list, Except.mapError, bind, Except.bind, pure, Except.pure, ne_eq, not_true_eq_false, ↓reduceIte]
  · intro item mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    have atItem := bare.get (i := j) (by simpa using hj) (by rw [← bare.length_eq]; simpa using hj)
    simpa using atItem

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open
