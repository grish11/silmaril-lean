module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Defs
import all Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Source.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.Column
import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain

open Silmaril.Formats Silmaril.Formats.Parquet
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
open Snapshot.FlatInt32Dictionary.V2.Codec (WithinBudget)
open DictionaryChunk.V2.Snappy.Scanner (Budget)

variable {l : Limits} {cap : Budget} {s : Bytes} {footerStart rows : Nat} {field : FlatScan.Field}
  {c : Footer.ColumnChunk} {m : Footer.ColumnMetadata} {chunk : Chunk}

public theorem frames (w : chunk.Wire l s footerStart field rows m) :
    m.codec = chunk.codec ∧ m.dictionaryPageOffset = chunk.dictionaryOffset ∧
    m.dataPageOffset = (chunk.dataStart : Int) ∧ Page.columnSpan footerStart m = some chunk.span ∧
    Page.readChunk (V2.Mixed.Layout.framing l m) s chunk.span = .ok chunk.frames ∧
    chunk.slots.length = rows := by
  cases chunk with
  | prior u => exact V2.Codec.Chunk.Wire.frames w
  | snappyPlain pos bs =>
    obtain ⟨wire, _⟩ := w
    refine ⟨wire.codec, wire.noDictionary, wire.firstData, wire.framed.1, ?_, wire.total⟩
    unfold V2.Mixed.Layout.framing
    rw [wire.noDictionary]
    exact wire.framed.2.1

public theorem plain (i : Nat) (snappy : c.metadata.codec = 1) (absent : c.metadata.dictionaryPageOffset = none) :
    readColumn l cap s footerStart rows i field c =
      (FlatScan.Snappy.V2.scanColumn l.plain.groups l.plain.pages cap.stored cap.expanded
        s footerStart field rows c).mapError (.plain i field.name) ∧
    V2.Codec.readColumn l cap s footerStart rows i field c = .error (.column i field.name (.column .missingDictionary)) :=
  ⟨ite_eq_left ⟨snappy, absent⟩, V2.Codec.snappy_without_dictionary i snappy absent⟩

public theorem prior (i : Nat) (other : ¬ (c.metadata.codec = 1 ∧ c.metadata.dictionaryPageOffset = none)) :
    readColumn l cap s footerStart rows i field c = (V2.Codec.readColumn l cap s footerStart rows i field c).mapError .prior :=
  ite_eq_right other

public theorem read (i : Nat) (w : chunk.Wire l s footerStart field rows c.metadata)
    (budget : WithinBudget cap c.metadata) :
    ∃ v, readColumn l cap s footerStart rows i field c = .ok v ∧ v.cells.toList = chunk.slots := by
  cases chunk with
  | prior u =>
    obtain ⟨codec, mode, _⟩ := V2.Codec.Chunk.Wire.frames w
    have other : ¬ (c.metadata.codec = 1 ∧ c.metadata.dictionaryPageOffset = none) := by
      rw [codec, mode]
      cases u <;> simp [V2.Codec.Chunk.codec, V2.Codec.Chunk.dictionaryOffset]
    obtain ⟨v, run, slots⟩ := V2.Codec.readColumn_wire i w budget
    exact ⟨v, by rw [prior i other, run]; rfl, slots⟩
  | snappyPlain pos bs =>
    obtain ⟨wire, decl⟩ := w
    obtain ⟨stored, expanded⟩ := budget wire.codec
    rw [wire.sizes.2.2] at stored
    rw [decl.2.2] at expanded
    obtain ⟨v, run, slots⟩ := FlatScan.Snappy.V2.scanColumn_wire (maxStored := cap.stored)
      (maxExpanded := cap.expanded) wire decl (by omega) (by omega)
    exact ⟨v, by rw [(plain i wire.codec wire.noDictionary).1, run]; rfl, slots⟩

public theorem declared (w : chunk.Wire l s footerStart field rows m) :
    (∀ u : V2.Mixed.Chunk, u.Wire l s footerStart field rows m → V2.Mixed.Layout.Declared field.layout rows u m) ↔
      V2.Layout.Accounted m chunk.frames := by
  cases chunk with
  | prior u => exact Codec.declared (chunk := u) w
  | snappyPlain pos bs =>
    obtain ⟨wire, decl⟩ := w
    refine ⟨fun _ => wire.declared_iff.mp decl, fun _ u raw => ?_⟩
    have zero : m.codec = 0 := (V2.Codec.Chunk.Wire.frames (chunk := .uncompressed u) raw).1
    have := wire.codec
    omega

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
