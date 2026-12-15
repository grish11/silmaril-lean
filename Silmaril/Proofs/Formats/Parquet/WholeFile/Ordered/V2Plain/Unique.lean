module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Defs
import Silmaril.Formats.Parquet.Footer.Wire.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Thms
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Int32ByteArrayGroup (Limits)

variable {l r : Limits}

private theorem leaf_injective : Function.Injective leaf := by
  rintro ⟨a, k⟩ ⟨b, j⟩ eq
  cases k <;> cases j <;> rename_i x y <;> cases x <;> cases y <;>
    simp_all [leaf, Kind.physical, Kind.layout, FlatColumn.Layout.repetition]

private theorem schema_eq {s t : Scan.Schema String Kind}
    (eq : List.ofFn (fun i => leaf (s.kind i)) = List.ofFn (fun i => leaf (t.kind i))) : s = t := by
  obtain ⟨n, f⟩ := s
  obtain ⟨m, g⟩ := t
  have width : n = m := by simpa using congrArg List.length eq
  subst m
  congr 1
  funext i
  apply leaf_injective
  simpa using congrArg (fun xs => xs[i.val]?) eq

private theorem page_eq (node : Footer.SchemaElement) {source : Bytes} {frame : Page.Frame} {kind : Kind}
    {xs ys : List (Option (Value kind))} {m : Footer.ColumnMetadata} (raw : m.codec = 0)
    (x : PageSlots l source frame kind xs) (y : PageSlots r source frame kind ys) : xs = ys := by
  cases kind with
  | int32 layout =>
    have read := Int32ByteArrayGroup.V2Plain.decodeInt32_complete (limits := l)
      (leaf := node) raw (raw.symm ▸ x.1) x.2
    exact Int32ByteArrayGroup.V2Plain.decodeInt32_eq raw (raw.symm ▸ y.1) read
  | byteArray _ =>
    exact Int32ByteArrayGroup.V2Plain.ByteArray.FrameSlots.unique x.2.1 x.1 y.1

private theorem group_eq {source : Bytes} {start : Nat} {s : Scan.Schema String Kind} {g : Footer.RowGroup}
    {a b : Scan.Columns s Value} (framing : l.column.framing = r.column.framing)
    (left : Group l source start s g a) (right : Group r source start s g b) : a = b := by
  apply AlignedColumns.ext (left.1.trans right.1.symm)
  funext i
  obtain ⟨c, span, frames, xs, pos, _, raw, extent, wire, x, values⟩ := left.2 i
  obtain ⟨c', span', frames', ys, pos', _, _, extent', wire', y, values'⟩ := right.2 i
  cases Option.some.inj (pos.symm.trans pos')
  cases Option.some.inj (extent.symm.trans extent')
  rw [framing] at wire
  cases wire.unique wire'
  have pages : xs = ys := by
    apply List.ext_getElem (x.length_eq.symm.trans y.length_eq)
    intro j hx hy
    have bound : j < frames.length := x.length_eq.symm ▸ hx
    exact page_eq (leaf (s.kind i)) raw (x.get bound hx) (y.get bound hy)
  rw [values, values', pages]

theorem denote_eq (a : File l) (b : File r) (snapshot : l.snapshot = r.snapshot)
    (framing : l.column.framing = r.column.framing) (bytes : a.bytes = b.bytes) :
    a.denote = b.denote := by
  have parsed := Footer.readFooter_flat_wire (limits := l.snapshot.footer) a.framed a.wire
  rw [snapshot, bytes, Footer.readFooter_flat_wire (limits := r.snapshot.footer) b.framed b.wire] at parsed
  obtain ⟨span, metadata⟩ := Prod.mk.inj (Except.ok.inj parsed.symm)
  have schema := schema_eq (a.leaves.symm.trans (metadata ▸ b.leaves))
  clear parsed
  obtain ⟨src, f, m, _, _, _, _, s, _, xs, x⟩ := a
  obtain ⟨src', f', m', _, _, _, _, t, _, ys, y⟩ := b
  dsimp only at bytes span metadata schema
  subst src'
  subst f'
  subst m'
  subst t
  have groups : xs = ys := by
    apply List.ext_getElem (x.length_eq.symm.trans y.length_eq)
    intro j hx hy
    have bound : j < m.rowGroups.length := x.length_eq.symm ▸ hx
    exact group_eq framing (x.get bound hx) (y.get bound hy)
  simp only [File.denote, groups]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain
