module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Thms
import all Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Defs
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Layout

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner

open Silmaril.Formats Silmaril.Formats.Parquet
open DictionaryChunk DictionaryChunk.V2.Snappy DictionaryChunk.V2.Snappy.Scanner

variable {l : Limits} {cap : Budget} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {m : Footer.ColumnMetadata} {span : Footer.Span} {d : Dictionary} {bs : List Data}

private theorem located (w : ColumnWire l s start field rows m span d bs)
    (decl : Declared m d bs) (stored : storedBytes s d bs ≤ cap.stored)
    (expanded : expandedBytes d bs ≤ cap.expanded) :
    locate l cap start field rows m = .ok span := by
  simp [locate, w.path, w.physical, w.codec, w.count, Nat.not_lt.mpr w.rowLimit, w.noIndex,
    w.leading, w.sizes.2.2, decl.2.2, Nat.not_lt.mpr stored, Nat.not_lt.mpr expanded, w.framed.1]

private theorem planned {b : Data} (wire : b.Wire l s field.layout d.entries)
    (used : b.tag ∈ m.encodings ∧ (0 < b.definitions.length → 3 ∈ m.encodings)) :
    plan l field.layout (decide (8 ∈ m.encodings)) (decide (3 ∈ m.encodings)) b.frame =
      .ok (b.page field.layout) := by
  have tag : ¬ (b.tag ≠ 0 ∧ b.tag ≠ 8) := by
    rcases wire.values with h | h <;> simp [h.1]
  have ids : ¬ (b.tag = 8 ∧ 8 ∉ m.encodings) := fun ⟨e, no⟩ => no (e ▸ used.1)
  have levels : ¬ (0 < b.definitions.length ∧ 3 ∉ m.encodings) := fun ⟨n, no⟩ => no (used.2 n)
  simp [plan, wire.header, Data.detail, Nat.not_lt.mpr wire.storedLimit,
    Nat.not_lt.mpr wire.expandedLimit, tag, ids, levels, Internal.dataParameters, Data.page, Except.mapError, Except.map]

private theorem pages (all : ∀ b ∈ bs, b.Wire l s field.layout d.entries)
    (used : ∀ b ∈ bs, b.tag ∈ m.encodings ∧ (0 < b.definitions.length → 3 ∈ m.encodings)) :
    let ps := bs.map (Data.page field.layout)
    (bs.map Data.frame).mapM (plan l field.layout (decide (8 ∈ m.encodings)) (decide (3 ∈ m.encodings))) =
      .ok ps ∧
    (ps.map (·.params.numValues)).sum = (bs.flatMap Data.slots).length ∧
    (ps.mapM fun p => (Internal.decodePage l s (some d) p).mapError (Scanner.Error.data p.frame.header.start)) =
      .ok (bs.map Data.slots) := by
  induction bs with
  | nil => simp [pure, Except.pure]
  | cons b bs ih =>
    have wire := all b (.head _)
    have first := planned wire (used b (.head _))
    obtain ⟨more, total, run⟩ := ih (fun p h => all p (.tail _ h)) (fun p h => used p (.tail _ h))
    unfold Except.mapError at run
    simp only [List.map_cons, List.mapM_cons, first, more, (decodePage_wire wire).2, run,
      Except.mapError, bind, Except.bind, pure, Except.pure, List.sum_cons, total,
      List.flatMap_cons, List.length_append, show (b.page field.layout).params.numValues = b.slots.length from rfl,
      and_self]

public theorem complete (w : ColumnWire l s start field rows m span d bs)
    (decl : Declared m d bs) (stored : storedBytes s d bs ≤ cap.stored)
    (expanded : expandedBytes d bs ≤ cap.expanded) :
    Scanner.scanColumn l cap s start field rows m = .ok (bs.flatMap Data.slots) := by
  obtain ⟨_, read, leading, first⟩ := w.framed
  obtain ⟨entries, _, _, count, present⟩ := w.slots
  obtain ⟨planPages, total, decoded⟩ := pages w.data decl.2.1
  unfold Except.mapError at decoded
  have offset : (bs.map Data.frame).head?.map (fun f => (f.header.start : Int)) = some m.dataPageOffset := by
    simpa [Option.map_map, Function.comp_def] using first
  have size : m.totalUncompressedSize = (expandedSize (d.frame :: bs.map Data.frame) : Int) :=
    (w.declared_iff.mp decl).2.2
  have required : ¬ (field.layout = .required ∧ (bs.flatMap Data.slots).any Option.isNone) := by
    rintro ⟨req, h⟩
    simp [present req] at h
  simp only [Scanner.scanColumn, located w decl stored expanded, read, Except.mapError, bind, Except.bind,
    scanFrames, leading, offset, size, w.entries.crc, Option.isSome_none, Bool.false_eq_true, decl.1,
    planPages, total, count, entries, Array.toArray_toList, decoded,
    show (bs.map Data.slots).flatten = bs.flatMap Data.slots from rfl, required,
    ne_eq, not_true_eq_false, ↓reduceIte]

public theorem ok_iff {xs : List (Option Int32)} (w : ColumnWire l s start field rows m span d bs) :
    Scanner.scanColumn l cap s start field rows m = .ok xs ↔
      Declared m d bs ∧ storedBytes s d bs ≤ cap.stored ∧ expandedBytes d bs ≤ cap.expanded ∧
        xs = bs.flatMap Data.slots := by
  constructor
  · intro h
    obtain ⟨_, _, _, pos, first, rest, loc, _, _, _, _, read, _, _, acc, stored, expanded⟩ := accounted h
    cases Option.some.inj (loc.symm.trans w.framed.1)
    have same := Except.ok.inj (read.symm.trans w.framed.2.1)
    rw [same] at acc stored expanded
    rw [w.sizes.1] at stored
    rw [w.sizes.2.1] at expanded
    have decl := w.declared_iff.mpr acc
    exact ⟨decl, stored, expanded, Except.ok.inj (h.symm.trans (complete w decl stored expanded))⟩
  · rintro ⟨decl, stored, expanded, rfl⟩
    exact complete w decl stored expanded

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner
