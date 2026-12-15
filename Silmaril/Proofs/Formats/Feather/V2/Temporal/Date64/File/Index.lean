module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.File.Defs
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Footer.Thms
import Silmaril.Formats.Feather.V2.Temporal.Date64.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import all Silmaril.Formats.Arrow.DateFile.Defs
import Silmaril.Formats.Arrow.DateFile.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Date64
open Silmaril.Formats.Feather.V2.Temporal.Date64.File

variable {limits : Limits} {input : KBytes} {name : String}
  {block : FileBlock} {xs : Millis} {n : Nat}

private theorem before {start cursor : Nat} {blocks : List FileBlock}
    (h : FileReader.BlocksFit start cursor blocks) : cursor + 8 ≤ start := by
  cases blocks with
  | nil => exact h.le
  | cons b _ =>
    obtain ⟨off, _, size, _, _, bound, _⟩ := h
    unfold FileBlock.endOffset at bound
    omega

public theorem read_index (w : IndexAt limits input name) :
    ∃ ix, DateFile.readIndex limits input = .ok ix ∧ ix.span = w.span ∧
      ix.schemaSize = w.schemaSize ∧ ix.field = field name ∧ ix.blocks = w.blocks := by
  have early := before w.fits
  have extent := w.span.extent
  have start : input.len - 10 - w.span.length = w.span.start := by omega
  have positive := w.span.positive
  have signed := w.signedLength
  have cap := w.footer.header.budget
  rw [KBytes.len_slice] at cap
  have span : FileReader.readFooterSpan limits input = .ok w.span := by
    simp (disch := omega) [FileReader.readFooterSpan, w.span.source, w.leading, w.padding, w.trailing,
      w.lengthWord, Nat.not_lt.mpr cap, start, w.span.aligned, ite_eq_right, dite_eq_right]
  have env := (readEnvelope_iff _ _ _ _ w.span.source).mpr w.schemaPrefix
  have eos := (readEnvelope_iff _ _ _ _ w.span.source).mpr w.eos
  refine ⟨⟨w.span, field name, w.blocks, w.schemaSize, w.fits⟩, ?_, rfl, rfl, rfl, rfl⟩
  simp [DateFile.readIndex, span, Metadata.Date64.read_footer w.footer, env,
    Nat.not_lt.mpr early, Metadata.Date64.read_schema w.schema, Metadata.Date64.schema,
    DateBatch.selectDateUnit, w.fits, eos, field, Except.mapError, bind, Except.bind, pure, Except.pure]

-- The exact indexed lengths make both entry points reach the same
-- DateValues.decodeBatch call on the original body.
private theorem block_decode (w : IndexAt limits input name) (mem : block ∈ w.blocks)
    (r : BlockAt limits input block xs) (ds : DateValues.Column) :
    DateFile.readRecord limits input (field name) block = .ok ds ↔
      DateBatch.decode limits (input.slice 16 w.schemaSize) (DateFile.metadataSlice input block)
        (DateFile.bodySlice input block) = .ok ds := by
  obtain ⟨_, align, size, pad, bodyAlign, inside⟩ := w.fits.block_range mem
  have env := (readEnvelope_iff _ _ _ _ w.span.source).mpr r.envelope
  have extent := w.span.extent
  have len : (DateFile.bodySlice input block).len = block.bodyLength := KBytes.len_slice ..
  have raw := (readBody_iff limits input (block.offset + block.metadataLength)
    block.bodyLength (DateFile.bodySlice input block)).mpr
    ⟨by omega, bodyAlign, len ▸ r.record.size, inside.trans (by omega), rfl⟩
  have msg := Metadata.read_record r.record.metadata
  have headerSize : 8 + (block.metadataLength - 8) = block.metadataLength := by omega
  simp [DateFile.readRecord, env, headerSize, msg, len, raw, DateBatch.decode, bodyAlign,
    Metadata.Date64.read_schema w.schema, Metadata.Date64.schema, DateBatch.selectDateUnit,
    field, DateStream.Field.decoder, DateStream.Field.descriptor, Except.mapError, bind, Except.bind]
  split <;> simp_all

private theorem selected (w : IndexAt limits input name) (pos : w.blocks[n]? = some block)
    (ds : DateValues.Column) :
    (DateFile.readIndex limits input >>= fun ix => ix.readAt limits n) = .ok (some ds) ↔
      DateFile.readRecord limits input (field name) block = .ok ds := by
  obtain ⟨ix, ok, _, _, f, bs⟩ := read_index w
  rw [ok]
  cases h : DateFile.readRecord limits input (field name) block <;>
    simp [DateFile.Index.readAt, bs, pos, f, h, Option.mapM, Except.mapError, bind, Except.bind]

public theorem indexed_iff (w : IndexAt limits input name) (pos : w.blocks[n]? = some block)
    (r : BlockAt limits input block xs) (ds : DateValues.Column) :
    (DateFile.readIndex limits input >>= fun ix => ix.readAt limits n) = .ok (some ds) ↔
      List.Forall₂ CivilSlot xs ds := by
  rw [selected w pos, block_decode w (List.mem_of_getElem? pos) r, decode_iff w.schema r.record]

public theorem accepted_iff (w : IndexAt limits input name) (pos : w.blocks[n]? = some block)
    (r : BlockAt limits input block xs) :
    (∃ ds, (DateFile.readIndex limits input >>= fun ix => ix.readAt limits n) = .ok (some ds)) ↔
      WholeDays xs := by
  simp only [selected w pos, block_decode w (List.mem_of_getElem? pos) r]
  exact Date64.accepted_iff w.schema r.record

public theorem absent_iff (w : IndexAt limits input name) :
    (DateFile.readIndex limits input >>= fun ix => ix.readAt limits n) = .ok none ↔
      w.blocks[n]? = none := by
  obtain ⟨ix, ok, _, _, _, bs⟩ := read_index w
  rw [ok, ← bs]
  exact ix.readAt_absent_iff n

public theorem traversal_iff (w : IndexAt limits input name) {batches : List Millis}
    (records : List.Forall₂ (fun b ys => Nonempty (BlockAt limits input b ys)) w.blocks batches)
    (dates : List DateValues.Column) :
    w.blocks.mapM (DateFile.readRecord limits input (field name)) = .ok dates ↔
      List.Forall₂ (List.Forall₂ CivilSlot) batches dates := by
  rw [List.mapM_eq_ok_iff_forall₂]
  have atIndex (i : Nat) (hb : i < w.blocks.length) (hx : i < batches.length) (ds : DateValues.Column) :
      DateFile.readRecord limits input (field name) w.blocks[i] = .ok ds ↔
        List.Forall₂ CivilSlot batches[i] ds := by
    obtain ⟨r⟩ := records.get hb hx
    exact (block_decode w (List.get_mem ..) r ds).trans (Date64.decode_iff w.schema r.record ds)
  constructor
  · intro h
    refine List.forall₂_iff_get.mpr ⟨records.length_eq.symm.trans h.length_eq, fun i hx hd => ?_⟩
    have hb := records.length_eq.symm ▸ hx
    exact (atIndex i hb hx _).mp (h.get hb hd)
  · intro h
    refine List.forall₂_iff_get.mpr ⟨records.length_eq.trans h.length_eq, fun i hb hd => ?_⟩
    have hx := records.length_eq ▸ hb
    exact (atIndex i hb hx _).mpr (h.get hx hd)

public theorem traversal_accepted_iff (w : IndexAt limits input name) {batches : List Millis}
    (records : List.Forall₂ (fun b ys => Nonempty (BlockAt limits input b ys)) w.blocks batches) :
    (∃ dates, w.blocks.mapM (DateFile.readRecord limits input (field name)) = .ok dates) ↔
      ∀ ys ∈ batches, WholeDays ys := by
  simp only [traversal_iff w records]
  generalize w.blocks = bs at records
  induction records with
  | nil => simp
  | @cons b ys _ rest first _ ih =>
    obtain ⟨r⟩ := first
    have one : (∃ ds, List.Forall₂ CivilSlot ys ds) ↔ WholeDays ys := by
      simp only [← Date64.decode_iff w.schema r.record]
      exact Date64.accepted_iff w.schema r.record
    rw [List.forall_mem_cons, ← one, ← ih]
    constructor
    · rintro ⟨_, h⟩
      cases h with | cons head tail => exact ⟨⟨_, head⟩, ⟨_, tail⟩⟩
    · rintro ⟨⟨_, head⟩, ⟨_, tail⟩⟩
      exact ⟨_, .cons head tail⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.File
