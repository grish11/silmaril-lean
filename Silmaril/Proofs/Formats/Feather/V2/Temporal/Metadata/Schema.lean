module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Prelude.Sector.Digits.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V1 (FBTable)
open Silmaril.Formats.Feather.V2.Temporal.Metadata

variable {s : KBytes} {t : FBTable} {i width n pos : Nat} {limits : Limits}

private def view (v : FBTable) : Table := ⟨v.start, v.stop, v.vtable, v.slots⟩

private theorem word (h : s.readLE pos width = some n) : uint s pos width = .ok n := by
  simp [uint, require, h]

private theorem forward (h : UOffset s i pos) : target s i = .ok pos := by
  have := h.forward
  simp [target, word h.word, check, show 4 ≤ pos - i by omega, h.small,
    show i + (pos - i) = pos by omega, bind, Except.bind, pure, Except.pure]

private theorem word32 (wf : s.wf = true) (h : s.readLE pos 4 = some n) : n < 2^32 := by
  rw [KBytes.readLE_eq _ wf] at h
  split at h
  · cases h
    have bound := Base256.leVal_lt ((s.toList.drop pos).take 4)
    have len : ((s.toList.drop pos).take 4).length = 4 := by simp; omega
    rw [len] at bound
    exact bound
  · contradiction

private theorem layout (wf : s.wf = true) (h : TableAt s t) :
    table s t.start = .ok (view t) := by
  obtain ⟨v, hv, _, addr⟩ := h.soffset
  have bound := word32 wf hv
  have addr' : (if v < 2^31 then t.start - v else t.start + (2^32 - v)) = t.vtable := by
    change (t.vtable : Int) = t.start - (if v < 2^31 then (v : Int) else (v : Int) - 2^32) at addr
    split <;> simp_all only [ite_true, ite_false] <;> omega
  have bounds := h.objectBounds
  have stop : t.start + (t.stop - t.start) = t.stop := by omega
  simp [table, view, h.startAligned.1, h.startAligned.2, word hv, addr',
    h.vtableAligned.1, h.vtableAligned.2, word h.vtableSize, word h.objectSize,
    h.vtableInside, bounds.2, show 4 ≤ t.stop - t.start by omega, stop,
    h.disjoint, check, bind, Except.bind, pure, Except.pure]

private theorem shape (h : t.slots ≤ n) : tableShape (view t) n = .ok () := by
  simp [tableShape, view, h]

private theorem at_slot {p : Option Nat} (h : SlotAt s t i width p) :
    slot s (view t) i width = .ok p := by
  cases h with
  | absent entry =>
    rcases entry with ⟨past, _⟩ | ⟨inside, read⟩
    · simp [slot, view, past, pure, Except.pure]
    · simp [slot, view, Nat.not_le.mpr inside, word read, bind, Except.bind, pure, Except.pure]
  | @present e entry positive aligned fits =>
    rcases entry with ⟨_, rfl⟩ | ⟨inside, read⟩
    · omega
    · simp [slot, view, Nat.not_le.mpr inside, word read, show e ≠ 0 by omega,
        positive, aligned, fits, check, bind, Except.bind, pure, Except.pure]

private theorem stored (h : SlotAt s t i width (some pos)) (inside : t.stop ≤ s.len) :
    uint s pos width = .ok (s.read pos width) := by
  cases h with
  | present _ _ _ fits =>
    apply word
    simp [KBytes.readLE, fits.trans inside]

private theorem number (h : ScalarField s t i width n) (inside : t.stop ≤ s.len) :
    scalar s (view t) i width = .ok n := by
  cases h with
  | default e => rw [scalar, at_slot e]; rfl
  | stored e => rw [scalar, at_slot e]; exact stored e inside

private theorem link {p : Option Nat} (h : RefField s t i p) :
    reference s (view t) i = .ok p := by
  cases h with
  | absent e => rw [reference, at_slot e]; rfl
  | present e addr =>
    simp [reference, at_slot e, Option.mapM, forward addr, bind, Except.bind]

private theorem elements {stride align first count : Nat} (h : VectorAt s t i stride align first count) :
    vector s (view t) i stride align = .ok (first, count) := by
  obtain ⟨h, alignment⟩ := h
  cases h with
  | absent e => rw [vector, link e]; rfl
  | present e aligned size fits =>
    simp [vector, link e, word size, aligned, fits, alignment,
      check, bind, Except.bind, pure, Except.pure]

private theorem empty {stride align : Nat} {reason : Unsupported} (h : EmptyVector s t i stride) :
    emptyVector s (view t) i stride align reason = .ok () := by
  obtain ⟨first, v⟩ := h
  rw [emptyVector, elements (align := align) ⟨v, .inl rfl⟩]
  rfl

private theorem absent {reason : Unsupported} (h : FieldAbsent s t i) :
    noTable s (view t) i reason = .ok () := by
  rw [noTable, link (.absent h)]
  rfl

private theorem text {value : Option String} (h : TextAt s t i value) :
    optionalString s (view t) i = .ok value := by
  cases h with
  | absent ref => rw [optionalString, link ref]; rfl
  | present value ref aligned size fits nul bytes =>
    simp [optionalString, link ref, Option.mapM, stringAt, stringSpan, word size, aligned, fits,
      word nul, bytes, String.fromUTF8?, value.isValidUTF8, check, bind, Except.bind, pure, Except.pure]

private theorem boolean {b : Bool} (h : ScalarField s t i 1 (if b then 1 else 0))
    (inside : t.stop ≤ s.len) : bool s (view t) i = .ok b := by
  simp only [Silmaril.Formats.Arrow.bool, number h inside]
  cases b <;> rfl

private theorem optional_number (h : ScalarField s t i width n) (inside : t.stop ≤ s.len) :
    ∃ p code, slot s (view t) i width = .ok p ∧
      p.mapM (fun addr => uint s addr width) = .ok code ∧ code.getD 0 = n := by
  cases h with
  | default e => exact ⟨none, none, at_slot e, rfl, rfl⟩
  | stored e =>
    refine ⟨_, some _, at_slot e, ?_, rfl⟩
    simp [Option.mapM, stored e inside]

private theorem field_type {tag : Nat} {ty : SchemaReader.FieldType} (h : TypeAt s t tag ty)
    (inside : t.stop ≤ s.len) : tag ≠ 0 ∧ readSchemaFieldType s tag (view t) = .ok ty := by
  cases h with
  | int32 slots width signed =>
    have sign := boolean (b := true) signed inside
    simp [readSchemaFieldType, primitiveFieldType, checkSignedInteger, shape slots, number width inside,
      sign, check, bind, Except.bind, pure, Except.pure]
  | utf8 slots =>
    simp [readSchemaFieldType, primitiveFieldType, shape slots.le, bind, Except.bind, pure, Except.pure]
  | @timestamp unit zone slots unitCode annotation =>
    obtain ⟨p, code, location, value, eq⟩ := optional_number unitCode inside
    have normalized := (SchemaReader.TimestampUnit.normalize_eq_ok_iff code unit).mpr eq
    simp [readSchemaFieldType, shape slots, location, value, normalized, text annotation,
      bind, Except.bind, pure, Except.pure]

private theorem field_at {f : SchemaReader.Field} (wf : s.wf = true) (h : FieldAt s pos f) :
    (do fieldWith s (← target s pos) (readSchemaFieldType s) SchemaReader.Field.mk) = .ok f := by
  obtain ⟨nonzero, ty⟩ := field_type h.kind h.typeLayout.objectBounds.2
  have inside := h.layout.objectBounds.2
  simp [forward h.link, fieldWith, layout wf h.layout, shape h.shape, string, text h.label, h.nameEq,
    boolean h.nullable inside, number h.typeTag inside, nonzero, link h.typeRef,
    layout wf h.typeLayout, ty, absent h.dictionary, empty h.children, empty h.custom,
    check, require, bind, Except.bind, pure, Except.pure]

private theorem map_entries {α : Type} {R : Nat → α → Prop} {is : List Nat} {xs : List α}
    (h : List.Forall₂ R is xs) (f : Nat → Except Error α)
    (atIndex : ∀ i x, R i x → f i = .ok x) : is.mapM f = .ok xs := by
  induction h with
  | nil => rfl
  | cons head _ ih => rw [List.mapM_cons, atIndex _ _ head, ih]; rfl

private theorem schema_at {schema : SchemaReader.Schema} (wf : s.wf = true)
    (table : TableAt s t) (w : SchemaAt limits s t schema) :
    normalizedSchema limits s (view t) = .ok schema := by
  have fields := map_entries w.fields (fun i => do
    fieldWith s (← target s (w.first + 4 * i)) (readSchemaFieldType s) SchemaReader.Field.mk)
    (fun _ _ ⟨h⟩ => field_at wf h)
  simp only [bind, Except.bind] at fields
  simp [normalizedSchema, schemaWith, schemaFields, shape w.shape, number w.endian table.objectBounds.2,
    readSchemaEndianness, elements w.vector, Nat.not_lt.mpr w.budget, empty w.custom, empty w.features,
    fields, ← w.little, bind, Except.bind, pure, Except.pure]

private theorem message_at {tag length : Nat} (msg : MessageAt limits s tag length) (nonzero : tag ≠ 0) :
    messageParts limits s = .ok (tag, view msg.payload, length) := by
  have h := msg.header
  have inside := h.layout.objectBounds.2
  simp [messageParts, h.source, Nat.not_lt.mpr h.budget, forward h.root, layout h.source h.layout,
    shape h.shape, number h.version inside, number msg.typeTag inside, nonzero, link msg.typeRef,
    layout h.source msg.layout, number msg.bodyLength inside, Nat.not_le.mpr msg.signedLength,
    empty h.custom, require, check, bind, Except.bind, pure, Except.pure]

public theorem read_schema {schema : SchemaReader.Schema} (w : SchemaMessage limits s schema) :
    SchemaReader.readMessage limits s = .ok schema := by
  obtain ⟨msg, ⟨sch⟩⟩ := w
  rw [SchemaReader.readMessage, message_at msg (by decide)]
  exact schema_at msg.header.source msg.layout sch

private theorem long (h : LongAt s pos n) : natural64 s pos = .ok n := by
  simp [natural64, word h.1, check, h.2, bind, Except.bind, pure, Except.pure]

private theorem block_at {block : FileBlock} (h : BlockAt s pos block) :
    readFileBlock s pos = .ok block := by
  obtain ⟨offset, len, signed, body⟩ := h
  simp [readFileBlock, long offset, word len, signed, long body, check, bind, Except.bind, pure, Except.pure]

public theorem read_footer {footer : SchemaReader.FileFooter} (w : FooterAt limits s footer) :
    SchemaReader.readFileFooter limits s = .ok footer := by
  have h := w.header
  have root : fileFooterTable limits s = .ok (view w.root) := by
    simp [fileFooterTable, h.source, Nat.not_lt.mpr h.budget, forward h.root,
      layout h.source h.layout, shape h.shape, number h.version h.layout.objectBounds.2,
      bind, Except.bind, pure, Except.pure]
  have blocks := map_entries w.blocks (fun i => readFileBlock s (w.first + 24 * i))
    (fun _ _ b => block_at b)
  simp [SchemaReader.readFileFooter, fileFooterWith, root, empty w.dictionaries, empty h.custom,
    link w.schemaRef, require, layout h.source w.layout, schema_at h.source w.layout w.schema,
    fileRecordBlocks, elements w.vector, Nat.not_lt.mpr w.budget, blocks, bind, Except.bind,
    pure, Except.pure]

public theorem read_record {record : RecordBatch} {length : Nat} (w : BatchAt limits s record length) :
    readMessage limits s = .ok ⟨.recordBatch record, length⟩ := by
  have nodes := map_entries w.nodes (readNodeAt s w.nodeStart) (by
    intro i node h
    simp [readNodeAt, long h.1, long h.2, bind, Except.bind, pure, Except.pure])
  have buffers := map_entries w.buffers (readBufferAt s w.bufferStart) (by
    intro i b h
    simp [readBufferAt, long h.1, long h.2, bind, Except.bind, pure, Except.pure])
  have vectors : batchVectors limits s (view w.msg.payload) =
      .ok ⟨record.rowCount, w.nodeStart, record.nodes.length, w.bufferStart, record.buffers.length⟩ := by
    simp [batchVectors, shape w.shape, number w.rows w.msg.layout.objectBounds.2, w.signed,
      Nat.not_lt.mpr w.budget, elements w.nodeVector, elements w.bufferVector, check,
      bind, Except.bind, pure, Except.pure]
  have parsed : batch limits s (view w.msg.payload) = .ok record := by
    simp [batch, vectors, Nat.not_lt.mpr w.nodeLimit, Nat.not_lt.mpr w.bufferLimit,
      absent w.compression, empty w.variadic, nodes, buffers, bind, Except.bind, pure, Except.pure]
  simp [readMessage, message_at w.msg (by decide), parsed, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata
