module

public import Silmaril.Formats.Arrow.TimestampBatch.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Formats.ColumnarTimestamp.Wire.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms

namespace Silmaril.Proofs.Formats.Arrow.TimestampBatch

open Silmaril Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Arrow.TimestampBatch

public theorem bindSchema_iff {schema : SchemaReader.Schema} {binding : Binding} :
    bindSchema schema = .ok binding ↔
      ∃ name nullable unit timezone,
        schema = ⟨.little, [⟨name, nullable, .timestamp unit timezone⟩]⟩ ∧
        binding = ⟨name, nullable, ⟨tickUnit unit, timezone⟩⟩ := by
  obtain ⟨endian, fields⟩ := schema
  cases endian with
  | big => simp [bindSchema]
  | little =>
    cases fields with
    | nil => simp [bindSchema]
    | cons field rest =>
      cases rest with
      | cons next rest => simp [bindSchema]
      | nil =>
        obtain ⟨name, nullable, kind⟩ := field
        cases kind <;> simp [-Bool.exists_bool, bindSchema, eq_comm (a := binding)]

public theorem batchView_layout {limits : Limits} {binding : Binding} {message : Message}
    {body : KBytes} {view : View} (checked : batchView limits binding message body = .ok view) :
    message.bodyLength = body.len ∧ body.len % 8 = 0 ∧
      ∃ batch node bitmap data,
        message.header = .recordBatch batch ∧ batch.nodes = [node] ∧ batch.buffers = [bitmap, data] ∧
        node.length = batch.rowCount ∧ BuffersFit body.len 0 [bitmap, data] ∧
        node.nullCount ≤ node.length ∧ (binding.nullable = false → node.nullCount = 0) ∧
        Body.BitmapExtent (Body.sliceBuffer body bitmap) node.length ∧ 8 * node.length ≤ data.length ∧
        view = ⟨node, Body.sliceBuffer body bitmap, ⟨(body.slice data.offset (8 * node.length)).toByteArray⟩⟩ := by
  unfold batchView at checked
  split at checked
  · contradiction
  split at checked
  · contradiction
  rename_i extent
  have ⟨length, aligned⟩ := not_or.mp extent
  split at checked
  · contradiction
  split at checked
  · contradiction
  split at checked
  · contradiction
  · rename_i batch kind
    split at checked
    · contradiction
    split at checked
    · rename_i node bitmap data nodes buffers
      split at checked
      · rename_i layout
        dsimp only at checked
        split at checked
        · rename_i bitmapOk
          split at checked
          · rename_i values
            cases checked
            exact ⟨not_not.mp length, not_not.mp aligned, batch, node, bitmap, data, kind, nodes,
              buffers, layout.1, layout.2, bitmapOk.1, bitmapOk.2.1, bitmapOk.2.2, values, rfl⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction

private theorem validAt_congr {left right : KBytes} (wfLeft : left.wf = true)
    (wfRight : right.wf = true) (same : left ≈ right) (slot : Nat) :
    Body.validAt left slot = Body.validAt right slot := by
  simp [Body.validAt, KBytes.len_eq_of_equiv wfLeft wfRight same,
    KBytes.get?_congr wfLeft wfRight same]

private theorem slotWire_congr {binding : Binding} {left right : KBytes}
    (wfLeft : left.wf = true) (wfRight : right.wf = true) (same : left ≈ right)
    (entry : Value binding × Nat) (value : Option (Value binding)) :
    SlotWire left entry value ↔ SlotWire right entry value := by
  constructor <;> intro wire
  · rcases wire with ⟨valid, hvalid, rfl⟩
    exact ⟨valid, by simpa [validAt_congr wfLeft wfRight same entry.2] using hvalid, rfl⟩
  · rcases wire with ⟨valid, hvalid, rfl⟩
    exact ⟨valid, by simpa [validAt_congr wfLeft wfRight same entry.2] using hvalid, rfl⟩

private theorem slotWire_rightUnique {binding : Binding} (bitmap : KBytes) :
    Relator.RightUnique (SlotWire (binding := binding) bitmap) := by
  intro entry left right hleft hright
  rcases hleft with ⟨validLeft, hvalidLeft, rfl⟩
  rcases hright with ⟨validRight, hvalidRight, rfl⟩
  rw [hvalidLeft] at hvalidRight
  cases hvalidRight
  rfl

private theorem place_iff {binding : Binding} (bitmap : KBytes) (entry : Value binding × Nat)
    (value : Option (Value binding)) : place bitmap entry = .ok value ↔ SlotWire bitmap entry value := by
  cases bit : Body.validAt bitmap entry.2 <;> simp [place, SlotWire, bit, pure, Except.pure, eq_comm]

private theorem placeSlots_iff {binding : Binding} (bitmap : KBytes)
    (entries : List (Value binding × Nat)) (slots : Column binding) :
    entries.mapM (place bitmap) = .ok slots ↔ List.Forall₂ (SlotWire bitmap) entries slots := by
  induction entries generalizing slots with
  | nil => cases slots <;> simp [pure, Except.pure]
  | cons entry rest ih =>
    rw [List.mapM_cons]
    cases first : place bitmap entry <;> cases remaining : rest.mapM (place bitmap) <;>
      cases slots <;> simp [first, remaining, ← place_iff, ← ih, bind, Except.bind, pure, Except.pure]

public theorem decodeBatch_sound {limits : Limits} {binding : Binding} {message : Message}
    {body : KBytes} {slots : Column binding} (read : decodeBatch limits binding message body = .ok slots) :
    ∃ view ticks, batchView limits binding message body = .ok view ∧
      binding.metadata.decodeBufferLE view.node.length view.values = .ok ticks ∧
      List.Forall₂ (SlotWire view.validity) ticks.zipIdx slots ∧
      slots.length = view.node.length ∧ slots.countP Option.isNone = view.node.nullCount := by
  cases arranged : batchView limits binding message body with
  | error e => simp [TimestampBatch.decodeBatch, arranged, bind, Except.bind] at read
  | ok view =>
    cases words : binding.metadata.decodeBufferLE view.node.length view.values with
    | error e => simp [TimestampBatch.decodeBatch, arranged, words, Except.mapError, bind, Except.bind] at read
    | ok ticks =>
      cases observed : ticks.zipIdx.mapM (place view.validity) with
      | error e => simp [TimestampBatch.decodeBatch, arranged, words, observed, Except.mapError, bind, Except.bind] at read
      | ok values =>
        by_cases nulls : values.countP Option.isNone = view.node.nullCount
        · simp only [TimestampBatch.decodeBatch, arranged, words, observed, nulls, Except.mapError, bind, Except.bind,
            pure, Except.pure, ne_eq, not_true_eq_false, ↓reduceIte, Except.ok.injEq] at read
          subst slots
          have wire := (placeSlots_iff view.validity _ _).mp observed
          have length := (ColumnarTimestamp.Wire.encodeLE_decodeLE words).1
          exact ⟨view, ticks, rfl, words, wire, (by simpa using wire.length_eq.symm.trans (List.length_zipIdx.trans length)), nulls⟩
        · simp [TimestampBatch.decodeBatch, arranged, words, observed, nulls, Except.mapError, bind, Except.bind] at read

public theorem decodeBatch_congr {limits : Limits} {binding : Binding} {message : Message}
    {left right : KBytes} {slots : Column binding}
    (wfLeft : left.wf = true) (wfRight : right.wf = true) (same : KBytes.Equiv left right)
    (decodedLeft : decodeBatch limits binding message left = .ok slots) :
    decodeBatch limits binding message right = .ok slots := by
  obtain ⟨view, ticks, hview, hticks, wire, _, hnulls⟩ := decodeBatch_sound decodedLeft
  obtain ⟨bodyLength, aligned, batch, node, bitmap, data, hheader, hnodes, hbuffers,
    hrows, hfits, hnullCount, hnullable, hbitmap, hsize, hviewExact⟩ := batchView_layout hview
  subst view
  have budgetRead := hview
  unfold batchView at budgetRead
  split at budgetRead
  · contradiction
  split at budgetRead
  · contradiction
  split at budgetRead
  · contradiction
  rename_i bodyBudget
  have hbodyBudgetLeft : left.len ≤ limits.bodyBytes := le_of_not_gt bodyBudget
  split at budgetRead
  · contradiction
  rename_i fieldsZero
  have hfieldsPositive : 0 < limits.fields := Nat.pos_of_ne_zero fieldsZero
  rw [hheader] at budgetRead
  simp at budgetRead
  split at budgetRead
  · contradiction
  rename_i rowsBudget
  have hrowsLimit : batch.rowCount ≤ limits.rows := le_of_not_gt rowsBudget
  have lenEq : left.len = right.len := KBytes.len_eq_of_equiv wfLeft wfRight same
  have hbodyRight : message.bodyLength = right.len := by
    rw [← lenEq]
    exact bodyLength
  have halignedRight : right.len % 8 = 0 := by
    rw [← lenEq]
    exact aligned
  have hfitsRight : BuffersFit right.len 0 [bitmap, data] := by
    simpa [lenEq] using hfits
  have bitmapLeft : bitmap.offset + bitmap.length ≤ left.len := hfits.1.2.2
  have bitmapRight : bitmap.offset + bitmap.length ≤ right.len := by
    simpa [lenEq] using bitmapLeft
  have bitmapLeftWf : (Body.sliceBuffer left bitmap).wf = true :=
    KBytes.wf_slice _ _ _ wfLeft bitmapLeft
  have bitmapRightWf : (Body.sliceBuffer right bitmap).wf = true :=
    KBytes.wf_slice _ _ _ wfRight bitmapRight
  have bitmapSame : Body.sliceBuffer left bitmap ≈ Body.sliceBuffer right bitmap := by
    simpa [Body.sliceBuffer] using KBytes.slice_congr wfLeft wfRight same bitmapLeft
  have bitmapLenEq : (Body.sliceBuffer left bitmap).len = (Body.sliceBuffer right bitmap).len :=
    KBytes.len_eq_of_equiv bitmapLeftWf bitmapRightWf bitmapSame
  have hbitmapRight : Body.BitmapExtent (Body.sliceBuffer right bitmap) node.length := by
    rcases hbitmap with hzero | hrowsBound
    · left
      rw [← bitmapLenEq]
      exact hzero
    · right
      rw [← bitmapLenEq]
      exact hrowsBound
  have dataLeft : data.offset + data.length ≤ left.len := hfits.2.1.2.2
  have dataValuesLeft : data.offset + 8 * node.length ≤ left.len := by
    omega
  have dataValuesRight : data.offset + 8 * node.length ≤ right.len := by
    rw [← lenEq]
    exact dataValuesLeft
  have dataSame : left.slice data.offset (8 * node.length) ≈ right.slice data.offset (8 * node.length) :=
    KBytes.slice_congr wfLeft wfRight same dataValuesLeft
  have valuesEq :
      (⟨(right.slice data.offset (8 * node.length)).toByteArray⟩ : Bytes) =
        ⟨(left.slice data.offset (8 * node.length)).toByteArray⟩ := by
    apply congrArg Bytes.mk
    exact (KBytes.toByteArray_eq_iff).2 (KBytes.equiv_symm dataSame)
  have hbodyBudgetRightLe : right.len ≤ limits.bodyBytes := by
    simpa [lenEq] using hbodyBudgetLeft
  have hbodyBudgetRight : ¬ limits.bodyBytes < right.len := by
    exact not_lt.mpr hbodyBudgetRightLe
  have hfieldsNonzero : limits.fields ≠ 0 := Nat.ne_of_gt hfieldsPositive
  have hrowsBound : ¬ limits.rows < batch.rowCount := not_lt.mpr hrowsLimit
  have hnullCountRows : node.nullCount ≤ batch.rowCount := by simpa [hrows] using hnullCount
  have hbitmapRightRows : Body.BitmapExtent (Body.sliceBuffer right bitmap) batch.rowCount := by
    simpa [hrows] using hbitmapRight
  have hsizeRows : 8 * batch.rowCount ≤ data.length := by
    simpa [hrows] using hsize
  have hlayoutRight : node.length = batch.rowCount ∧ BuffersFit right.len 0 [bitmap, data] :=
    ⟨hrows, hfitsRight⟩
  have hnullableRight : binding.nullable = false → node.nullCount = 0 := hnullable
  have hviewRight :
      batchView limits binding message right =
        .ok ⟨node, Body.sliceBuffer right bitmap,
          ⟨(right.slice data.offset (8 * node.length)).toByteArray⟩⟩ := by
    unfold batchView
    simp [wfRight, hbodyRight, halignedRight, hbodyBudgetRight, hfieldsNonzero, hrowsBound,
      hheader, hnodes, hbuffers, hlayoutRight, hnullCountRows, hbitmapRightRows, hsizeRows]
    exact hnullableRight
  have hticksRight :
      binding.metadata.decodeBufferLE node.length
        ⟨(right.slice data.offset (8 * node.length)).toByteArray⟩ = .ok ticks := by
    rw [valuesEq]
    exact hticks
  have wireRight :
      List.Forall₂ (SlotWire (Body.sliceBuffer right bitmap)) ticks.zipIdx slots := by
    apply (List.forall₂_iff_get).2
    refine ⟨wire.length_eq, ?_⟩
    intro i hti hsi
    have slotLeft := wire.get hti hsi
    exact (slotWire_congr bitmapLeftWf bitmapRightWf bitmapSame _ _).1 slotLeft
  have hplacesRight :
      ticks.zipIdx.mapM (place (Body.sliceBuffer right bitmap)) = .ok slots :=
    (placeSlots_iff (Body.sliceBuffer right bitmap) ticks.zipIdx slots).2 wireRight
  unfold TimestampBatch.decodeBatch
  rw [hviewRight]
  change
    (do
      let ticks ← Except.mapError (fun _ => Error.malformed Malformed.bodyValues)
        (binding.metadata.decodeBufferLE node.length
          ⟨(right.slice data.offset (8 * node.length)).toByteArray⟩)
      let slots ← List.mapM (place (Body.sliceBuffer right bitmap)) ticks.zipIdx
      if List.countP Option.isNone slots ≠ node.nullCount then
        throw (Error.malformed Malformed.validityBitmap)
      else
        pure slots) = .ok slots
  rw [hticksRight]
  simp [Except.mapError]
  have hplaceStage :
      (do
        let ticks' ← Except.ok ticks
        let slots ← List.mapM (place (Body.sliceBuffer right bitmap)) ticks'.zipIdx
        if List.countP Option.isNone slots = node.nullCount then
          pure slots
        else
          throw (Error.malformed Malformed.validityBitmap)) =
      (do
        let slots ← List.mapM (place (Body.sliceBuffer right bitmap)) ticks.zipIdx
        if List.countP Option.isNone slots = node.nullCount then
          pure slots
        else
          throw (Error.malformed Malformed.validityBitmap)) := by
    rfl
  rw [hplaceStage, hplacesRight]
  have hslotStage :
      (do
        let slots' ← Except.ok slots
        if List.countP Option.isNone slots' = node.nullCount then
          pure slots'
        else
          throw (Error.malformed Malformed.validityBitmap)) =
      (if List.countP Option.isNone slots = node.nullCount then
        .ok slots
      else
        .error (Error.malformed Malformed.validityBitmap)) := by
    rfl
  rw [hslotStage]
  simp [hnulls]

public theorem readBatch_binds {limits : Limits} {schemaMetadata recordMetadata body : KBytes}
    {observation : Observation} (read : readBatch limits schemaMetadata recordMetadata body = .ok observation) :
    ∃ schema message,
      SchemaReader.readMessage limits schemaMetadata = .ok schema ∧
      bindSchema schema = .ok observation.binding ∧
      Arrow.readMessage limits recordMetadata = .ok message ∧
      decodeBatch limits observation.binding message body = .ok observation.slots := by
  cases schemaRead : SchemaReader.readMessage limits schemaMetadata with
  | error e => simp [readBatch, schemaRead, bind, Except.bind] at read
  | ok schema =>
    cases bindRead : bindSchema schema with
    | error e => simp [readBatch, schemaRead, bindRead, bind, Except.bind] at read
    | ok binding =>
      cases recordRead : Arrow.readMessage limits recordMetadata with
      | error e => simp [readBatch, schemaRead, bindRead, recordRead, bind, Except.bind] at read
      | ok message =>
        cases values : decodeBatch limits binding message body with
        | error e => simp [readBatch, schemaRead, bindRead, recordRead, values, bind, Except.bind] at read
        | ok slots =>
          simp only [readBatch, schemaRead, bindRead, recordRead, values, bind, Except.bind,
            pure, Except.pure, Except.ok.injEq] at read
          subst observation
          exact ⟨schema, message, rfl, bindRead, rfl, values⟩

public theorem readBatch_sound {limits : Limits} {schemaMetadata recordMetadata body : KBytes}
    {observation : Observation} (read : readBatch limits schemaMetadata recordMetadata body = .ok observation) :
    ∃ name nullable unit timezone message view ticks,
      SchemaReader.readMessage limits schemaMetadata =
        .ok ⟨.little, [⟨name, nullable, .timestamp unit timezone⟩]⟩ ∧
      observation.binding = ⟨name, nullable, ⟨tickUnit unit, timezone⟩⟩ ∧
      Arrow.readMessage limits recordMetadata = .ok message ∧
      batchView limits observation.binding message body = .ok view ∧
      observation.binding.metadata.decodeBufferLE view.node.length view.values = .ok ticks ∧
      List.Forall₂ (SlotWire view.validity) ticks.zipIdx observation.slots ∧
      observation.slots.length = view.node.length ∧
      observation.slots.countP Option.isNone = view.node.nullCount := by
  obtain ⟨schema, message, hschema, hbind, hmessage, hdecode⟩ := readBatch_binds read
  obtain ⟨name, nullable, unit, timezone, rfl, hbinding⟩ := (bindSchema_iff).mp hbind
  obtain ⟨view, ticks, hview, hticks, hslots, hlength, hnulls⟩ := decodeBatch_sound hdecode
  exact ⟨name, nullable, unit, timezone, message, view, ticks,
    by simpa using hschema,
    hbinding, hmessage, hview, hticks, hslots, hlength, hnulls⟩

end Silmaril.Proofs.Formats.Arrow.TimestampBatch
