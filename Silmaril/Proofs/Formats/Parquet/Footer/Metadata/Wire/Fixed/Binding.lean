module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Defs
import Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire.Fixed.Read
import Silmaril.Proofs.Formats.Parquet.Footer.Metadata.Wire.Fixed.Validate
import Silmaril.Formats.Parquet.Footer.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Open.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Thms
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.Page.Defs

namespace Silmaril.Proofs.Formats.Parquet.Footer.Wire.Fixed

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.Footer
open Silmaril.Formats.Parquet.Footer.Wire.Fixed
open ByteStreamSplitPage.V2Fixed (Leaf)
open Int32ByteArrayGroup.V2Plain (dataSpan)

variable {l : Snapshot.Limits} {r : Root} (f : Source l r)

public theorem footer_read :
    readFooter l.footer f.bytes = .ok (f.footer, f.metadata) :=
  readFooter_ok_iff.mpr ⟨f.framed, _, framed_slice f.framed, readMetadataPrefix_wire f.wire⟩

private theorem flat_schema : FlatProjection.Events.FlatSchema f.metadata.schema := by
  obtain ⟨root, leaves, shape, _, _, _, arity, _, names, typed⟩ := f.valid.schema
  refine ⟨root, leaves, shape, arity, names, ?_⟩
  intro e he
  obtain ⟨layout, _, h⟩ := typed e he
  exact ⟨by simp [h.physical], h.arity, by rw [h.repetition]; cases layout <;> simp [FlatColumn.Layout.repetition]⟩

public theorem leaf_at {i : Nat} {e : SchemaElement} (loc : f.metadata.schema.tail[i]? = some e) :
    ∃ layout width, Leaf e layout width := by
  obtain ⟨_, _, shape, _, _, _, _, _, _, typed⟩ := f.valid.schema
  rw [shape] at loc
  exact typed e (List.mem_of_getElem? loc)

public theorem open_bind {Failure : Type*} :
    ∃ s, Snapshot.check (Failure := Failure) l f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      s.groupCount = f.metadata.rowGroups.length ∧ (∀ j, s.groupAt j = f.metadata.rowGroups[j]?) ∧
      ∀ (i : Nat) e layout width, f.metadata.schema.tail[i]? = some e → Leaf e layout width →
        ∃ b, FlatColumn.bindColumn s ⟨e.name, .fixedLenByteArray, layout⟩ = .ok b ∧
          b.columnOrdinal = i ∧ b.leaf = e ∧ b.leaf.typeLength = some (width : Int) ∧
          ByteStreamSplitPage.selectKind b.leaf .fixedLenByteArray = .ok (.fixedLenBytes width) := by
  let s : Snapshot.Checked := ⟨f.bytes, f.footer, f.metadata, f.metadata.rowGroups.toArray, false, false⟩
  have ok : Snapshot.check (Failure := Failure) l f.bytes = .ok s := by
    simp only [Snapshot.check, footer_read f, validate_fixed f.valid, Except.mapError, bind, Except.bind,
      pure, Except.pure, s]
  obtain ⟨count, pos⟩ := Snapshot.check_groups ok
  refine ⟨s, ok, rfl, rfl, rfl, count, pos, ?_⟩
  intro i e layout width loc matched
  let b : FlatColumn.Binding s ⟨e.name, .fixedLenByteArray, layout⟩ :=
    ⟨i, e, by rw [← List.getElem?_tail]; exact loc, rfl, matched.physical, matched.repetition⟩
  exact ⟨b, FlatProjection.Events.bindColumn_complete (flat_schema f) b, rfl, rfl, matched.declared, matched.select⟩

public theorem column_at {j i : Nat} {g : RowGroup} {e : SchemaElement}
    (group : f.metadata.rowGroups[j]? = some g) (leaf : f.metadata.schema.tail[i]? = some e) :
    ∃ c, g.columns[i]? = some c ∧ c.metadata.pathInSchema = [e.name] ∧
      c.metadata.physicalType = .fixedLenByteArray ∧ ColumnBounds f.footer.start c := by
  obtain ⟨_, _, paths, bounds⟩ := f.valid.groups g (List.mem_of_getElem? group)
  have pair := congrArg (fun xs => xs[i]?) paths
  simp only [List.getElem?_map, leaf, Option.map_some] at pair
  cases loc : g.columns[i]? with
  | none => simp [loc] at pair
  | some c =>
    simp only [loc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at pair
    exact ⟨c, rfl, pair.1, pair.2, bounds c (List.mem_of_getElem? loc)⟩

public theorem split_span {g : RowGroup} {c : ColumnChunk} {start : Nat}
    (h : Split g c.metadata) (bounds : ColumnBounds start c) :
    DataInterval start c.metadata.dataPageOffset c.metadata.totalCompressedSize ∧
      Page.columnSpan start c.metadata = some (dataSpan c.metadata) := by
  have fits := bounds.2.2.1
  rw [h.dictionary] at fits
  refine ⟨fits, ?_⟩
  rw [Page.columnSpan, h.dictionary]
  exact ite_eq_left fits

public theorem split_at {j i : Nat} {g : RowGroup} {e : SchemaElement}
    (group : f.metadata.rowGroups[j]? = some g) (leaf : f.metadata.schema.tail[i]? = some e)
    (tags : ∀ c ∈ g.columns, Split g c.metadata) :
    ∃ layout width c, Leaf e layout width ∧ g.columns[i]? = some c ∧
      c.metadata.pathInSchema = [e.name] ∧ c.metadata.physicalType = .fixedLenByteArray ∧
      Split g c.metadata ∧ ColumnBounds f.footer.start c ∧
      Page.columnSpan f.footer.start c.metadata = some (dataSpan c.metadata) := by
  obtain ⟨layout, width, h⟩ := leaf_at f leaf
  obtain ⟨c, pos, path, typ, bounds⟩ := column_at f group leaf
  have split := tags c (List.mem_of_getElem? pos)
  exact ⟨layout, width, c, h, pos, path, typ, split, bounds, (split_span split bounds).2⟩

public theorem same_position {r' : Root} (other : Source l r') (same : f.bytes = other.bytes)
    {i : Nat} {e e' : SchemaElement} {layout layout' : FlatColumn.Layout} {w w' : Nat}
    (here : f.metadata.schema.tail[i]? = some e) (there : other.metadata.schema.tail[i]? = some e')
    (a : Leaf e layout w) (b : Leaf e' layout' w') :
    e = e' ∧ layout = layout' ∧ w = w' := by
  have first := footer_read f
  rw [same, footer_read other] at first
  have eq := congrArg Prod.snd (Except.ok.inj first)
  change other.metadata = f.metadata at eq
  rw [eq, here] at there
  cases Option.some.inj there
  have sizes := Option.some.inj (a.declared.symm.trans b.declared)
  have reps := Option.some.inj (a.repetition.symm.trans b.repetition)
  refine ⟨rfl, ?_, by omega⟩
  cases layout <;> cases layout' <;> cases reps <;> rfl

end Silmaril.Proofs.Formats.Parquet.Footer.Wire.Fixed
