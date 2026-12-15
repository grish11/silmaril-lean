module

public import Silmaril.Formats.Feather.V2.Dictionary.Updates.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Prelude.Sector.Digits.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Updates

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V1 (FBTable)
open Silmaril.Formats.Feather.V2.Temporal.Metadata
open Silmaril.Formats.Feather.V2.Dictionary.Updates

-- Relate the shared FlatBuffers geometry to the private Arrow table operations.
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

private theorem boolean {b : Bool} (h : ScalarField s t i 1 (if b then 1 else 0))
    (inside : t.stop ≤ s.len) : bool s (view t) i = .ok b := by
  simp only [Silmaril.Formats.Arrow.bool, number h inside]
  cases b <;> rfl

private theorem map_entries {α : Type} {R : Nat → α → Prop} {is : List Nat} {xs : List α}
    (h : List.Forall₂ R is xs) (f : Nat → Except Error α)
    (atIndex : ∀ i x, R i x → f i = .ok x) : is.mapM f = .ok xs := by
  induction h with
  | nil => rfl
  | cons head _ ih => rw [List.mapM_cons, atIndex _ _ head, ih]; rfl

private theorem message_at {tag length : Nat} (msg : MessageAt limits s tag length) (nonzero : tag ≠ 0) :
    messageParts limits s = .ok (tag, view msg.payload, length) := by
  have h := msg.header
  have inside := h.layout.objectBounds.2
  simp [messageParts, h.source, Nat.not_lt.mpr h.budget, forward h.root, layout h.source h.layout,
    shape h.shape, number h.version inside, number msg.typeTag inside, nonzero, link msg.typeRef,
    layout h.source msg.layout, number msg.bodyLength inside, Nat.not_le.mpr msg.signedLength,
    empty h.custom, require, check, bind, Except.bind, pure, Except.pure]

private theorem long (h : LongAt s pos n) : natural64 s pos = .ok n := by
  simp [natural64, word h.1, check, h.2, bind, Except.bind, pure, Except.pure]

private theorem data_eq {r : RecordBatch} (w : DataAt limits s t r) :
    batch limits s (view t) = .ok r := by
  have nodes := map_entries w.nodes (readNodeAt s w.nodeStart) (by
    intro i node h
    simp [readNodeAt, long h.1, long h.2, bind, Except.bind, pure, Except.pure])
  have buffers := map_entries w.buffers (readBufferAt s w.bufferStart) (by
    intro i b h
    simp [readBufferAt, long h.1, long h.2, bind, Except.bind, pure, Except.pure])
  have vectors : batchVectors limits s (view t) =
      .ok ⟨r.rowCount, w.nodeStart, r.nodes.length, w.bufferStart, r.buffers.length⟩ := by
    simp [batchVectors, shape w.shape, number w.rows w.layout.objectBounds.2, w.signed,
      Nat.not_lt.mpr w.rowLimit, elements w.nodeVector, elements w.bufferVector, check,
      bind, Except.bind, pure, Except.pure]
  simp [batch, vectors, Nat.not_lt.mpr w.nodeLimit, Nat.not_lt.mpr w.bufferLimit,
    absent w.compression, empty w.variadic, nodes, buffers, bind, Except.bind, pure, Except.pure]

public theorem metadata {m : Dictionary.BatchMessage} (w : HeaderAt limits s m) :
    Dictionary.readBatchMessage limits s = .ok m := by
  cases w with
  | dictionary w =>
    have inside := w.msg.layout.objectBounds.2
    have id : Dictionary.signedId s (view w.msg.payload) = .ok (signedValue 8 w.word) := by
      rw [Dictionary.signedId, number w.idSlot inside]
      rfl
    simp [Dictionary.readBatchMessage, Dictionary.readBatchMessageFor, message_at w.msg (by decide),
      shape w.shape, id, boolean w.flag inside, link w.link, require,
      layout w.msg.header.source w.record.layout, data_eq w.record, ← w.kind,
      bind, Except.bind, pure, Except.pure]
  | record w =>
    let data : DataAt limits s w.msg.payload _ :=
      ⟨w.msg.layout, w.shape, w.rows, w.signed, w.budget, w.nodeStart, w.bufferStart, w.nodeVector,
        w.bufferVector, w.nodeLimit, w.bufferLimit, w.compression, w.variadic, w.nodes, w.buffers⟩
    simp [Dictionary.readBatchMessage, Dictionary.readBatchMessageFor, message_at w.msg (by decide),
      data_eq data, bind, Except.bind, pure, Except.pure]

public theorem footer_entry {input : KBytes} {ds : List FileBlock}
    (v : FooterVector limits input ds) (i : Fin ds.length) :
    BlockAt (input.slice v.span.start v.span.length) (v.first + 24 * i.val) ds[i.val] := by
  have words := v.blocks.get (by simp) i.isLt
  simpa only [List.get_eq_getElem, List.getElem_range] using words

public theorem footer_unique {input : KBytes} {ds es : List FileBlock}
    (v : FooterVector limits input ds) (u : FooterVector limits input es) : ds = es := by
  have len := v.lengthWord.symm.trans u.lengthWord
  have start : v.span.start = u.span.start := by
    have := v.span.extent
    have := u.span.extent
    omega
  have right := u.header
  have vec := u.vector
  rw [← start, ← len] at right vec
  have pos := Except.ok.inj ((forward v.header.root).symm.trans (forward right.root))
  have table' := layout right.source right.layout
  rw [← pos] at table'
  have root := Except.ok.inj ((layout v.header.source v.header.layout).symm.trans table')
  have vec' := elements vec
  rw [← root] at vec'
  obtain ⟨first, count⟩ := Prod.mk.inj (Except.ok.inj ((elements v.vector).symm.trans vec'))
  apply List.ext_getElem count
  intro i hi hj
  have a := footer_entry v ⟨i, hi⟩
  have b := footer_entry u ⟨i, hj⟩
  rw [← start, ← len, ← first] at b
  have off := Option.some.inj (a.1.1.symm.trans b.1.1)
  have md := Option.some.inj (a.2.1.symm.trans b.2.1)
  have body := Option.some.inj (a.2.2.2.1.symm.trans b.2.2.2.1)
  exact congrArg₂ (fun p n => FileBlock.mk p.1 p.2 n) (congrArg₂ Prod.mk off md) body

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Updates
