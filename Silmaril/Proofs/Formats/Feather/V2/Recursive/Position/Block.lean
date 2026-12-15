module

public import Silmaril.Formats.Feather.V2.Recursive.Position.Defs
import Silmaril.Proofs.Formats.Feather.V2.Recursive.Position.Frame
import Silmaril.Formats.Feather.V2.Recursive.Schema.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Recursive.Position

open Silmaril.Formats
open Arrow (FileBlock)
open Arrow.FileReader (BlocksFit readFooterSpan)
open Arrow.RecursiveSchema.Batch
open Feather.V2.Recursive.Position

variable {lim : Arrow.RecursiveSchema.Limits} {input : KBytes} {schema : Arrow.RecursiveSchema.Schema}
  {blocks : List FileBlock} (ix : IndexAt lim input schema blocks)

private theorem before {start cursor : Nat} (fits : BlocksFit start cursor blocks) :
    cursor + 8 ≤ start ∧ ∀ b ∈ blocks, b.endOffset + 8 ≤ start := by
  induction blocks generalizing cursor with
  | nil => exact ⟨fits.le, by simp⟩
  | cons b bs ih =>
    obtain ⟨atPos, _, _, _, _, _, tail⟩ := fits
    obtain ⟨endPos, ends⟩ := ih tail
    refine ⟨?_, by simpa using And.intro endPos ends⟩
    unfold FileBlock.endOffset at endPos
    omega

public theorem framing :
    readFooterSpan lim.ipc input = .ok ix.span ∧
      Arrow.readEnvelope lim.ipc input 8 = .ok (.metadata ix.size) ∧
      Arrow.RecursiveSchema.readMessage lim (input.slice 16 ix.size) = .ok schema ∧
      Arrow.readEnvelope lim.ipc input (ix.span.start - 8) = .ok .eos := by
  refine ⟨?_, (Arrow.readEnvelope_iff _ _ _ _ ix.span.source).mpr ix.envelope,
    (Feather.V2.Recursive.Schema.message_iff ix.message schema).mpr
      ⟨rfl, ix.depthBound, ix.fieldBound, ix.arity⟩,
    (Arrow.readEnvelope_iff _ _ _ _ ix.span.source).mpr ix.marker⟩
  have extent := ix.span.extent
  have start : input.len - 10 - ix.span.length = ix.span.start := by omega
  have positive := ix.span.positive
  have room := (before ix.fits).1
  have cap := ix.footer.header.budget
  rw [KBytes.len_slice] at cap
  simp (disch := omega) [readFooterSpan, ix.span.source, ix.leading, ix.padding, ix.trailing,
    ix.lengthWord, Nat.not_le.mpr ix.signedLength, Nat.not_lt.mpr cap,
    start, ix.span.aligned, ite_eq_right, dite_eq_right]

public theorem footer_fields :
    Arrow.RecursiveSchema.FieldsWire (input.slice ix.span.start ix.span.length) lim.depth
      ix.footer.fields.first schema.fields.length schema.fields ix.used :=
  (Feather.V2.Recursive.Schema.fields_iff ix.footer.header.source ix.footer.fields.fields
    _ _ _).mpr ⟨rfl, rfl, ix.depthBound, ix.arity⟩

public theorem ordered (ix : IndexAt lim input schema blocks) :
    blocks.length ≤ lim.ipc.batches ∧
      blocks.Pairwise (fun a b => a.endOffset ≤ b.offset) :=
  ⟨ix.footer.budget, ix.fits.block_order⟩

public theorem absent :
    blocks = [] ↔ 16 + ix.size + 8 = ix.span.start := by
  have fits := ix.fits
  cases blocks with
  | nil => exact ⟨fun _ => fits, fun _ => rfl⟩
  | cons b bs =>
    have bound := (before fits).2 b (by simp)
    have start := fits.1
    have minSize := fits.2.2.1
    unfold FileBlock.endOffset at bound
    constructor
    · intro bad; contradiction
    · intro bad; omega

variable {i : Nat} {b : FileBlock}

public theorem ordinal (pos : blocks[i]? = some b) :
    Feather.V2.Temporal.Metadata.BlockAt (input.slice ix.span.start ix.span.length)
      (ix.footer.first + 24 * i) b ∧
    16 + ix.size ≤ b.offset ∧ b.offset % 8 = 0 ∧ 8 ≤ b.metadataLength ∧
      b.metadataLength % 8 = 0 ∧ b.bodyLength % 8 = 0 ∧ b.endOffset + 8 ≤ ix.span.start := by
  obtain ⟨idx, rfl⟩ := List.getElem?_eq_some_iff.mp pos
  have words := ix.footer.entries.get (by simpa using idx) idx
  simp only [List.get_eq_getElem, List.getElem_range] at words
  have mem := List.getElem_mem idx
  obtain ⟨low, align, prefixSize, md, body, _⟩ := ix.fits.block_range mem
  exact ⟨words, low, align, prefixSize, md, body, (before ix.fits).2 _ mem⟩

variable {limits : Limits} (w : RecordAt limits schema input b.offset)

public theorem extents_iff :
    (∃ f, readFrame limits schema input b.offset = .ok f ∧
      8 + f.metadataSize = b.metadataLength ∧ f.header.bodyLength = b.bodyLength) ↔ Extents w := by
  obtain ⟨f, read, size, hdr, _⟩ := frame_eq w
  have len : f.header.bodyLength = w.len := congrArg (·.bodyLength) hdr
  simp [read, size, len, Extents]

public theorem selected (index : IndexAt limits.schema input schema blocks)
    (pos : blocks[i]? = some b) (fit : Extents w)
    {p : Semantics.Observation} {out : Rows.Observation}
    (h : w.Physical p) (slots : Rows.ProjectionWire p out) :
    ∃ f, readFrame limits schema input b.offset = .ok f ∧ w.Matches f ∧
      f.next = b.endOffset ∧ f.next + 8 ≤ index.span.start ∧
      f.body.toList = (input.toList.drop (b.offset + b.metadataLength)).take b.bodyLength ∧
      Semantics.decode f = .ok p ∧ Rows.decode f = .ok out ∧
      out.rows.length = w.record.rowCount ∧ ∀ row ∈ out.rows, Rows.RowFits schema.fields row := by
  obtain ⟨f, read, hf, phys, rows, count, typed⟩ := exact_rows w h slots
  have bound := (ordinal index pos).2.2.2.2.2.2
  have start : b.offset + 8 + w.size = b.offset + b.metadataLength := by rw [Nat.add_assoc, fit.1]
  have endPos : f.next = b.endOffset := by rw [hf.2.2.2.2.2, start, fit.2]; rfl
  refine ⟨f, read, hf, endPos, endPos.symm ▸ bound, ?_, phys, rows, count, typed⟩
  rw [hf.2.2.1, RecordAt.body, Feather.V2.Recursive.Batch.bodySlice,
    KBytes.toList_slice _ _ _ w.frame.source w.frame.inside, start, fit.2]

end Silmaril.Proofs.Formats.Feather.V2.Recursive.Position
