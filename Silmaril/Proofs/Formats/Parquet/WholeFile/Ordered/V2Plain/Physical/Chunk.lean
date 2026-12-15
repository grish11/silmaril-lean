module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Page
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Page.Checksum.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical
open RecursiveSchema
open ListPath.Chunk (State)
open Repeated.Chunk (storedChunkBytes rawChunkBytes)

variable {limits : Int32ByteArrayGroup.Limits} {snapshot : Snapshot.Checked}
  {layout : FlatColumn.Layout} {width group column : Nat} {frames : List Page.Frame}
  {caps : Tree.Physical.Limits}

private theorem geometry {source : Bytes} {span : Footer.Span} {a b : Nat}
    (chain : Page.Chain span a b frames) (bound : span.stop ≤ source.length) :
    a + storedChunkBytes frames = b ∧ ∀ f ∈ frames, Page.Checksum.PayloadWithin source f := by
  induction chain with
  | nil => simp [storedChunkBytes]
  | cons within _ ih =>
    refine ⟨?_, List.forall_mem_cons.mpr ⟨Page.Checksum.payloadWithin_of_frameWithin within bound, ih.2⟩⟩
    obtain ⟨_, start, progress, adjacent, size, _⟩ := within
    simp only [storedChunkBytes, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem totals {k : WholeFile.Kind} {pages : List (List (Option (WholeFile.Value k)))}
    {c : Footer.ColumnChunk} {span : Footer.Span}
    (original : Page.columnSpan snapshot.footer.start c.metadata = some span)
    (framed : Page.HeaderWire.ChunkFrames caps.rows.chunk.framing snapshot.bytes span frames)
    (wire : List.Forall₂ (fun f xs => PageSlots limits snapshot.bytes f k xs) frames pages)
    (bounds : ChunkBounds caps c span frames) :
    c.metadata.totalCompressedSize = Int.ofNat (storedChunkBytes frames) ∧
      c.metadata.totalUncompressedSize = Int.ofNat (rawChunkBytes frames) ∧
      ∀ f ∈ frames, Page.Checksum.PayloadWithin snapshot.bytes f := by
  obtain ⟨size, within⟩ := geometry framed.2.2.2.toChain framed.2.1
  have stored : c.metadata.totalCompressedSize = Int.ofNat (storedChunkBytes frames) := by
    simp only [Page.columnSpan, Footer.checkDataSpan] at original
    split at original
    · cases Option.some.inj original
      dsimp only at size
      change c.metadata.totalCompressedSize = (↑(storedChunkBytes frames) : Int)
      omega
    · contradiction
  have eq : rawChunkBytes frames = storedChunkBytes frames := by
    clear original bounds size within stored framed
    induction wire with
    | nil => rfl
    | @cons f xs fs ps w _ ih =>
      have same : f.value.compressedSize = f.value.uncompressedSize := by
        cases k <;> obtain ⟨_, h⟩ := w.1.facts <;> exact h.sizes
      simpa only [rawChunkBytes, storedChunkBytes, List.map_cons, List.sum_cons, same, Nat.add_left_cancel_iff] using ih
  exact ⟨stored, by rw [bounds.sizes, stored, eq], within⟩

private theorem binaryWalk {plan : Repeated.PlainLeaf.Plan}
    (c : RecursiveSchema.ByteArray.CarrierFor snapshot plan group column)
    (rep : plan.maxRepetition = 0) (defn : plan.maxDefinition = layout.levels.maxDefinition)
    (count : c.chunk.metadata.numValues = c.rowGroup.numRows)
    {pages : List (List (Option Bytes))}
    (wire : List.Forall₂ (fun f xs => PageSlots limits snapshot.bytes f (.byteArray layout) xs) frames pages)
    (within : ∀ f ∈ frames, Page.Checksum.PayloadWithin snapshot.bytes f)
    (bounds : ∀ f ∈ frames, PageBounds caps.rows.chunk.toLimits f)
    (total : ∀ xs ∈ pages, (Int32ByteArrayGroup.V2Plain.ByteArray.slotWire xs).length ≤ caps.values.totalBytes)
    (values : limits.maxValueBytes ≤ caps.values.valueBytes)
    (n pos : Nat) (acc : List (Repeated.PlainLeaf.Chunk.ObservedPage Bytes))
    (len : pos + pages.flatten.length = c.rowGroup.numRows.toNat) :
    ∃ rest, Repeated.PlainLeaf.Chunk.decodeFrames (Plain.ByteArray.decode caps.values) caps.binary.chunk c
      frames n ⟨pos, pos, 0⟩ acc =
        .ok ⟨acc.reverse ++ rest, ⟨c.rowGroup.numRows.toNat, c.rowGroup.numRows.toNat, 0⟩⟩ ∧
      rest.map (·.frame) = frames ∧ rest.map (·.decoded.values) = pages ∧
      rest.flatMap (fun p => Tree.Occurrences.Plain.atoms Tree.Physical.Rows.Payload.byteArray p.decoded) =
        pages.flatten.map (atom layout Tree.Physical.Rows.Payload.byteArray) := by
  induction wire generalizing n pos acc with
  | nil => exact ⟨[], by simpa [Repeated.PlainLeaf.Chunk.decodeFrames] using len, rfl, rfl, rfl⟩
  | @cons f xs fs ps w _ ih =>
    simp only [List.forall_mem_cons] at within bounds total
    simp only [List.flatten_cons, List.length_append] at len
    obtain ⟨spans, read⟩ := binaryPage (caps := caps.binary) (start := ⟨pos, pos, 0⟩)
      (remaining := c.chunk.metadata.numValues.toNat - pos) (ceiling := c.rowGroup.numRows.toNat)
      rep defn w within.1 bounds.1 total.1 values (by omega) (by dsimp only; omega)
    let page : Repeated.PlainLeaf.Chunk.ObservedPage Bytes :=
      ⟨f, ⟨pos, pos, 0⟩, ⟨.ofV2 spans, List.replicate xs.length 0, xs.map (definition layout), xs,
        ⟨pos + xs.length, pos + xs.length, 0⟩⟩⟩
    obtain ⟨tail, walk, order, slots, atoms⟩ :=
      ih within.2 bounds.2 total.2 (n + 1) (pos + xs.length) (page :: acc) (by omega)
    refine ⟨page :: tail, ?_, by simp [page, order], by simp [page, slots], ?_⟩
    · rw [Repeated.PlainLeaf.Chunk.decodeFrames]
      change Repeated.PlainLeaf.Chunk.decodePage (Plain.ByteArray.decode caps.values) _ _ _ _ _ _ _ = _ at read
      simp only [read, Except.mapError, bind, Except.bind]
      simpa only [page, List.reverse_cons, List.append_assoc, List.singleton_append] using walk
    · simp only [List.flatMap_cons, atoms, List.flatten_cons, List.map_append]
      rw [show Tree.Occurrences.Plain.atoms _ page.decoded = _ from zipAtoms _ xs]

private theorem signedWalk (c : Tree.SignedBinding snapshot width group column)
    (codec : c.codec = .uncompressed) (kind : c.plan.leaf.2 = .int32)
    (rep : c.plan.repetitions = 0) (defn : c.plan.definitions = layout.levels.maxDefinition)
    (count : c.chunk.metadata.numValues = c.rowGroup.numRows)
    {pages : List (List (Option Int32))}
    (wire : List.Forall₂ (fun f xs => PageSlots limits snapshot.bytes f (.int32 layout) xs) frames pages)
    (within : ∀ f ∈ frames, Page.Checksum.PayloadWithin snapshot.bytes f)
    (bounds : ∀ f ∈ frames, PageBounds caps.rows.chunk.toLimits f)
    (n pos : Nat) (acc : List ListPath.Chunk.ObservedPage)
    (len : pos + pages.flatten.length = c.rowGroup.numRows.toNat) :
    ∃ rest, ListPath.Chunk.decodeFrames caps.rows.chunk c.carrier (ListPath.Chunk.wrappers c.plan) none
      frames n ⟨pos, pos, 0⟩ acc =
        .ok ⟨acc.reverse ++ rest, ⟨c.rowGroup.numRows.toNat, c.rowGroup.numRows.toNat, 0⟩, none⟩ ∧
      rest.map (·.frame) = frames ∧
      rest.map (·.decoded.atoms) = pages.map (List.map (atom layout RecursiveSchema.Chunk.Word.int32)) := by
  induction wire generalizing n pos acc with
  | nil => exact ⟨[], by simpa [ListPath.Chunk.decodeFrames] using len, rfl, rfl⟩
  | @cons f xs fs ps w _ ih =>
    simp only [List.forall_mem_cons] at within bounds
    simp only [List.flatten_cons, List.length_append] at len
    obtain ⟨spans, read⟩ := signedPage (start := ⟨pos, pos, 0⟩)
      (remaining := c.chunk.metadata.numValues.toNat - pos) (ceiling := c.rowGroup.numRows.toNat)
      kind rep defn w within.1 bounds.1 (by omega) (by dsimp only; omega)
    let page : ListPath.Chunk.ObservedPage :=
      ⟨f, ⟨pos, pos, 0⟩, ⟨.ofV2 spans, xs.map (atom layout RecursiveSchema.Chunk.Word.int32),
        ⟨pos + xs.length, pos + xs.length, 0⟩⟩⟩
    obtain ⟨tail, walk, order, slots⟩ := ih within.2 bounds.2 (n + 1) (pos + xs.length) (page :: acc) (by omega)
    refine ⟨page :: tail, ?_, by simp [page, order], by simp [page, slots]⟩
    rw [ListPath.Chunk.decodeFrames]
    simp only [Tree.SignedBinding.carrier, codec, read, Except.mapError, bind, Except.bind]
    simpa only [Tree.SignedBinding.carrier, codec, page, List.reverse_cons, List.append_assoc, List.singleton_append] using walk

public theorem binaryChunk {plan : Repeated.PlainLeaf.Plan}
    (c : RecursiveSchema.ByteArray.CarrierFor snapshot plan group column)
    (rep : plan.maxRepetition = 0) (defn : plan.maxDefinition = layout.levels.maxDefinition)
    (count : c.chunk.metadata.numValues = c.rowGroup.numRows)
    {pages : List (List (Option Bytes))}
    (framed : Page.HeaderWire.ChunkFrames caps.rows.chunk.framing snapshot.bytes c.span frames)
    (wire : List.Forall₂ (fun f xs => PageSlots limits snapshot.bytes f (.byteArray layout) xs) frames pages)
    (bounds : ChunkBounds caps c.chunk c.span frames)
    (total : ∀ xs ∈ pages, (Int32ByteArrayGroup.V2Plain.ByteArray.slotWire xs).length ≤ caps.values.totalBytes)
    (values : limits.maxValueBytes ≤ caps.values.valueBytes)
    (len : pages.flatten.length = c.rowGroup.numRows.toNat) :
    ∃ out, RecursiveSchema.ByteArray.readFor caps.binary c = .ok out ∧ out.frames = frames ∧
      out.pages.map (·.decoded.values) = pages ∧
      out.pages.flatMap (fun p => Tree.Occurrences.Plain.atoms Tree.Physical.Rows.Payload.byteArray p.decoded) =
        pages.flatten.map (atom layout Tree.Physical.Rows.Payload.byteArray) := by
  obtain ⟨stored, raw, within⟩ := totals c.originalSpan framed wire bounds
  obtain ⟨ps, walk, order, slots, atoms⟩ :=
    binaryWalk c rep defn count wire within bounds.pages total values 0 0 [] (by simpa only [Nat.zero_add] using len)
  let out : RecursiveSchema.ByteArray.Observation := ⟨ps, ⟨c.rowGroup.numRows.toNat, c.rowGroup.numRows.toNat, 0⟩⟩
  refine ⟨out, ?_, order, slots, atoms⟩
  change Repeated.PlainLeaf.Chunk.decodeFrames (Plain.ByteArray.decode caps.binary.values) caps.binary.chunk c
    frames 0 {} [] = .ok out at walk
  have frameRead : Page.readChunk caps.binary.chunk.framing snapshot.bytes c.span = .ok frames :=
    Page.HeaderWire.readChunk_wire framed
  have byteCap : c.span.stop - c.span.start ≤ caps.binary.chunk.maxChunkBytes := bounds.bytes
  have slotCap : c.chunk.metadata.numValues.toNat ≤ caps.binary.chunk.maxSlots := bounds.slots
  have rowCap : c.rowGroup.numRows.toNat ≤ caps.binary.chunk.maxRows := count ▸ bounds.rows
  simp only [RecursiveSchema.ByteArray.readFor, Repeated.PlainLeaf.Chunk.read, Nat.not_lt.mpr byteCap,
    Nat.not_lt.mpr slotCap, Nat.not_lt.mpr rowCap, ↓reduceIte, frameRead, Except.mapError, bind, Except.bind, walk]
  simp [Repeated.PlainLeaf.Chunk.checkTotals, out, count, stored, raw]

public theorem signedChunk (c : Tree.SignedBinding snapshot width group column)
    (kind : c.plan.leaf.2 = .int32) (rep : c.plan.repetitions = 0)
    (defn : c.plan.definitions = layout.levels.maxDefinition)
    (codec : c.chunk.metadata.codec = 0) (plain : 8 ∉ c.chunk.metadata.encodings)
    (count : c.chunk.metadata.numValues = c.rowGroup.numRows)
    {pages : List (List (Option Int32))}
    (framed : Page.HeaderWire.ChunkFrames caps.rows.chunk.framing snapshot.bytes c.span frames)
    (wire : List.Forall₂ (fun f xs => PageSlots limits snapshot.bytes f (.int32 layout) xs) frames pages)
    (bounds : ChunkBounds caps c.chunk c.span frames)
    (len : pages.flatten.length = c.rowGroup.numRows.toNat) :
    ∃ out, c.read caps.rows.chunk = .ok out ∧ out.frames = frames ∧
      out.pages.map (·.decoded.atoms) = pages.map (List.map (atom layout RecursiveSchema.Chunk.Word.int32)) := by
  have identity : c.codec = .uncompressed := by
    simpa [codec, ListPath.Chunk.Codec.ofId] using c.originalCodec.symm
  obtain ⟨stored, raw, within⟩ := totals c.originalSpan framed wire bounds
  obtain ⟨ps, walk, order, slots⟩ :=
    signedWalk c identity kind rep defn count wire within bounds.pages 0 0 [] (by simpa only [Nat.zero_add] using len)
  let out : ListPath.Chunk.Observation := ⟨ps, ⟨c.rowGroup.numRows.toNat, c.rowGroup.numRows.toNat, 0⟩, none⟩
  refine ⟨out, ?_, order, slots⟩
  have leading : ListPath.Chunk.readPrefix caps.rows.chunk c.carrier c.encodings frames = .ok (none, frames) := by
    cases c.encodings with
    | plain => rfl
    | dictionary h _ _ => exact (plain h.2.1).elim
  have frameRead : Page.readChunk caps.rows.chunk.framing c.carrier.source c.carrier.span = .ok frames :=
    Page.HeaderWire.readChunk_wire framed
  have byteCap : c.carrier.span.stop - c.carrier.span.start ≤ caps.rows.chunk.maxChunkBytes := bounds.bytes
  have slotCap : c.carrier.slots ≤ caps.rows.chunk.maxSlots := bounds.slots
  have rowCap : c.carrier.rows ≤ caps.rows.chunk.maxRows := by
    change c.rowGroup.numRows.toNat ≤ _
    rw [← count]
    exact bounds.rows
  change ListPath.Chunk.decodeFrames caps.rows.chunk c.carrier (ListPath.Chunk.wrappers c.carrier.plan)
    none frames 0 {} [] = .ok out at walk
  simp only [Tree.SignedBinding.read, ListPath.Chunk.readCarrier, Nat.not_lt.mpr byteCap,
    Nat.not_lt.mpr slotCap, Nat.not_lt.mpr rowCap, ↓reduceIte, frameRead, leading, Except.mapError,
    bind, Except.bind, Option.isSome_none, Bool.toNat_false, walk]
  simp [ListPath.Chunk.checkTotals, Tree.SignedBinding.carrier, out, count, stored, raw]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical
