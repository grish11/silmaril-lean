module

public import Silmaril.Formats.Arrow.TimestampStream.Writer.Defs
import Silmaril.Formats.Arrow.MetadataWriter.TimestampSchema.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.TimestampStream.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer

open Silmaril.Formats Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.TimestampStream.Writer
open Silmaril.Formats.Arrow.MetadataWriter.Wire
open Silmaril.Numeric.Timestamp (TickUnit)

private theorem nameFragment_aligned (name : String) : Internal.nameFragmentSize name % 8 = 0 := by
  simpa [Internal.nameFragmentSize] using Arrow.Writer.padding_aligned (53 + name.utf8ByteSize)

theorem serializeSchema_of_supported {limits : Limits} {binding : TimestampBatch.Binding}
    (htz : binding.metadata.timezone = none ∨ binding.metadata.timezone = some "UTC")
    (hfields : 0 < limits.fields)
    (hsize : Internal.schemaSize binding < 2^31)
    (hbudget : Internal.schemaSize binding ≤ limits.metadataBytes) :
    Internal.serializeSchema limits binding =
      .ok (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding) := by
  unfold Internal.serializeSchema
  have htz' : ¬ (binding.metadata.timezone.isSome && binding.metadata.timezone != some "UTC") := by
    cases htz with
    | inl h => simp [h]
    | inr h => simp [h]
  have hfields' : limits.fields ≠ 0 := Nat.ne_of_gt hfields
  have hsize' : ¬ Internal.schemaSize binding ≥ 2^31 := by omega
  have hbudget' : ¬ Internal.schemaSize binding > limits.metadataBytes := by omega
  simp [htz', hfields', hsize', hbudget', pure, Except.pure]

theorem schemaMetadata_size (binding : TimestampBatch.Binding) :
    (Internal.schemaMetadata binding).len = Internal.schemaSize binding :=
  Arrow.MetadataWriter.TimestampSchema.schemaMetadata_size binding

private def schemaFieldType (binding : TimestampBatch.Binding) : SchemaReader.FieldType :=
  .timestamp
    (match binding.metadata.unit with
    | .second => .second
    | .millisecond => .millisecond
    | .microsecond => .microsecond
    | .nanosecond => .nanosecond)
    binding.metadata.timezone

private def schemaWitness (binding : TimestampBatch.Binding) : SchemaReader.Schema :=
  ⟨.little, [⟨binding.name, binding.nullable, schemaFieldType binding⟩]⟩

private def schemaFrame (binding : TimestampBatch.Binding) : KBytes :=
  StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding

private theorem schemaFrame_length (binding : TimestampBatch.Binding) :
    (schemaFrame binding).len = 8 + Internal.schemaSize binding := by
  change (StreamWriter.envelopeBytes (Internal.schemaSize binding)).len +
      (Internal.schemaMetadata binding).len = 8 + Internal.schemaSize binding
  rw [schemaMetadata_size]
  rfl

private theorem schemaSize_aligned (binding : TimestampBatch.Binding) :
    Internal.schemaSize binding % 8 = 0 := by
  have hfrag := nameFragment_aligned binding.name
  unfold Internal.schemaSize
  split <;> omega

private theorem bindSchema_witness (binding : TimestampBatch.Binding) :
    TimestampBatch.bindSchema (schemaWitness binding) = .ok binding := by
  obtain ⟨name, nullable, metadata⟩ := binding
  obtain ⟨unit, timezone⟩ := metadata
  cases unit <;> rfl

private theorem descriptor_eq {first second : TimestampBatch.Binding}
    (same : descriptor first = descriptor second) : first = second := by
  obtain ⟨firstName, firstNullable, ⟨firstUnit, firstZone⟩⟩ := first
  obtain ⟨secondName, secondNullable, ⟨secondUnit, secondZone⟩⟩ := second
  simp [descriptor] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  rfl

theorem readSchema_of_reader {limits : Limits} {binding : TimestampBatch.Binding}
    (hsize : Internal.schemaSize binding < 2^31)
    (hbudget : Internal.schemaSize binding ≤ limits.metadataBytes)
    (hread : SchemaReader.readMessage limits
      ((StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding).slice 8
        (Internal.schemaSize binding)) =
        .ok ⟨.little,
          [⟨binding.name, binding.nullable,
            .timestamp
              (match binding.metadata.unit with
              | .second => .second
              | .millisecond => .millisecond
              | .microsecond => .microsecond
              | .nanosecond => .nanosecond)
              binding.metadata.timezone⟩]⟩) :
    TimestampStream.readSchema limits
      (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding) =
      .ok ⟨binding,
        (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding).len⟩ := by
  have hpositive : 0 < Internal.schemaSize binding := by
    unfold Internal.schemaSize
    split <;> omega
  have henvelope : readEnvelope limits (schemaFrame binding) 0 = .ok (.metadata (Internal.schemaSize binding)) := by
    apply StreamWriter.readEnvelope_of_metadata
    · exact hpositive
    · exact hsize
    · exact schemaSize_aligned binding
    · exact hbudget
    · rw [schemaMetadata_size]
  have hwitness : TimestampBatch.bindSchema (schemaWitness binding) = .ok binding :=
    bindSchema_witness binding
  have hschema : TimestampStream.readSchema limits (schemaFrame binding) =
      .ok (binding, 8 + Internal.schemaSize binding) := by
    exact (TimestampStream.readSchema_iff limits (schemaFrame binding) binding
      (8 + Internal.schemaSize binding)).2 ⟨Internal.schemaSize binding, schemaWitness binding,
        henvelope, hread, hwitness, rfl⟩
  change TimestampStream.readSchema limits (schemaFrame binding) =
      .ok (binding, (schemaFrame binding).len)
  rw [schemaFrame_length binding]
  exact hschema

theorem emitSchema_of_supported_of_reader {limits : Limits} {binding : TimestampBatch.Binding}
    (htz : binding.metadata.timezone = none ∨ binding.metadata.timezone = some "UTC")
    (hfields : 0 < limits.fields)
    (hsize : Internal.schemaSize binding < 2^31)
    (hbudget : Internal.schemaSize binding ≤ limits.metadataBytes)
    (hread : SchemaReader.readMessage limits
      ((StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding).slice 8
        (Internal.schemaSize binding)) =
        .ok ⟨.little,
          [⟨binding.name, binding.nullable,
            .timestamp
              (match binding.metadata.unit with
              | .second => .second
              | .millisecond => .millisecond
              | .microsecond => .microsecond
              | .nanosecond => .nanosecond)
              binding.metadata.timezone⟩]⟩) :
    emitSchema limits binding =
      .ok (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding) := by
  unfold emitSchema
  rw [serializeSchema_of_supported htz hfields hsize hbudget]
  simp [Bind.bind, Except.bind]
  rw [readSchema_of_reader hsize hbudget hread]
  simp [Except.mapError, descriptor, Pure.pure, Except.pure]

theorem emitSchema_readback {limits : Limits} {binding : TimestampBatch.Binding} {frame : KBytes}
    (written : emitSchema limits binding = .ok frame) :
    TimestampStream.readSchema limits frame = .ok (binding, frame.len) := by
  cases serialized : Internal.serializeSchema limits binding with
  | error reason => simp [emitSchema, serialized, Bind.bind, Except.bind] at written
  | ok bytes =>
    cases observed : TimestampStream.readSchema limits bytes with
    | error reason => simp [emitSchema, serialized, observed, Bind.bind, Except.bind, Except.mapError] at written
    | ok result =>
      obtain ⟨read, next⟩ := result
      by_cases exactRead : next = bytes.len ∧ descriptor read = descriptor binding
      · have output : bytes = frame := by
          simpa [emitSchema, serialized, observed, exactRead, Bind.bind, Except.bind, Except.mapError,
            Pure.pure, Except.pure] using written
        cases output
        rw [observed, descriptor_eq exactRead.2, exactRead.1]
      · simp [emitSchema, serialized, observed, exactRead, Bind.bind, Except.bind, Except.mapError] at written

private theorem bind_ok {α β ε : Type} {input : Except ε α} {next : α → Except ε β} {out : β}
    (h : (input >>= next) = .ok out) : ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, h⟩

private theorem serialize_wire {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (serialized : Internal.serialize limits binding batches = .ok wire) :
    ∃ schema records, emitSchema limits.ipc binding = .ok schema ∧
      (batches.zipIdx.mapM fun (slots, index) => Internal.emitRecord limits.ipc binding slots index) = .ok records ∧
      wire = schema ++ records.foldr (· ++ ·) StreamWriter.eos := by
  unfold Internal.serialize at serialized
  split at serialized
  · contradiction
  · obtain ⟨_, _, ready⟩ := bind_ok serialized
    obtain ⟨schema, schemaOk, ready⟩ := bind_ok ready
    obtain ⟨records, recordsOk, ready⟩ := bind_ok ready
    exact ⟨schema, records, schemaOk, recordsOk, (Except.ok.inj ready).symm⟩

theorem emit_of_serialize_of_readback {limits : ObservationLimits}
    {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (serialized : Internal.serialize limits binding batches = .ok wire)
    (readback : TimestampStream.read limits.ipc wire = .ok ⟨binding, batches⟩) :
    emit limits binding batches = .ok wire := by
  unfold emit
  rw [serialized]
  simp [Bind.bind, Except.bind, Except.mapError]
  rw [readback]
  simp [descriptor, Pure.pure, Except.pure]

private theorem emit_checked {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (written : emit limits binding batches = .ok wire) :
    Internal.serialize limits binding batches = .ok wire ∧
      ∃ result, TimestampStream.read limits.ipc wire = .ok result ∧ result.binding = binding ∧
        result.batches.map TimestampBatch.Writer.tickCounts = batches.map TimestampBatch.Writer.tickCounts := by
  cases serialized : Internal.serialize limits binding batches with
  | error reason => simp [emit, serialized, Bind.bind, Except.bind] at written
  | ok actual =>
    cases observed : TimestampStream.read limits.ipc actual with
    | error reason => simp [emit, serialized, observed, Bind.bind, Except.bind, Except.mapError] at written
    | ok result =>
      by_cases exactRead : descriptor result.binding = descriptor binding ∧
          result.batches.map TimestampBatch.Writer.tickCounts = batches.map TimestampBatch.Writer.tickCounts
      · have output : actual = wire := by
          simpa [emit, serialized, observed, exactRead, Bind.bind, Except.bind, Except.mapError,
            Pure.pure, Except.pure] using written
        cases output
        exact ⟨rfl, result, observed, descriptor_eq exactRead.1, exactRead.2⟩
      · simp [emit, serialized, observed, exactRead, Bind.bind, Except.bind, Except.mapError] at written

theorem emit_wire {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (written : emit limits binding batches = .ok wire) :
    ∃ schema records, emitSchema limits.ipc binding = .ok schema ∧
      (batches.zipIdx.mapM fun (slots, index) => Internal.emitRecord limits.ipc binding slots index) = .ok records ∧
      wire = schema ++ records.foldr (· ++ ·) StreamWriter.eos :=
  serialize_wire (emit_checked written).1

theorem emit_readback {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (written : emit limits binding batches = .ok wire) :
    ∃ result, TimestampStream.read limits.ipc wire = .ok result ∧ result.binding = binding ∧
      result.batches.map TimestampBatch.Writer.tickCounts = batches.map TimestampBatch.Writer.tickCounts :=
  (emit_checked written).2

private theorem tickSlot_injective {binding : TimestampBatch.Binding} :
    Function.Injective (Option.map fun tick : TimestampBatch.Value binding => tick.ticks) := by
  intro left right same
  cases left with
  | none =>
      cases right with
      | none => rfl
      | some right =>
          simp at same
  | some left =>
      cases right with
      | none =>
          simp at same
      | some right =>
          change some left.ticks = some right.ticks at same
          have ht : left.ticks = right.ticks := Option.some.inj same
          cases left
          cases right
          simp at ht
          cases ht
          rfl

private theorem tickCounts_injective {binding : TimestampBatch.Binding} :
    Function.Injective (@TimestampBatch.Writer.tickCounts binding) := by
  intro left
  induction left with
  | nil =>
      intro right same
      cases right with
      | nil => rfl
      | cons rightHead rightTail =>
          simp [TimestampBatch.Writer.tickCounts] at same
  | cons leftHead leftTail ih =>
      intro right same
      cases right with
      | nil =>
          simp [TimestampBatch.Writer.tickCounts] at same
      | cons rightHead rightTail =>
          simp [TimestampBatch.Writer.tickCounts] at same
          have hhead : leftHead = rightHead := tickSlot_injective same.1
          have htail : leftTail = rightTail := ih same.2
          cases hhead
          cases htail
          rfl

private theorem batchCounts_injective {binding : TimestampBatch.Binding} :
    Function.Injective (List.map (@TimestampBatch.Writer.tickCounts binding)) := by
  intro left
  induction left with
  | nil =>
      intro right same
      cases right with
      | nil => rfl
      | cons rightHead rightTail =>
          simp at same
  | cons leftHead leftTail ih =>
      intro right same
      cases right with
      | nil =>
          simp at same
      | cons rightHead rightTail =>
          simp at same
          have hhead : leftHead = rightHead := tickCounts_injective same.1
          have htail : leftTail = rightTail := ih same.2
          cases hhead
          cases htail
          rfl

theorem emit_roundtrip {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (written : emit limits binding batches = .ok wire) :
    TimestampStream.read limits.ipc wire = .ok ⟨binding, batches⟩ := by
  obtain ⟨result, read, hbinding, hcounts⟩ := emit_readback written
  cases result with
  | mk resultBinding resultBatches =>
      simp at hbinding
      subst resultBinding
      have hcounts' : resultBatches.map TimestampBatch.Writer.tickCounts =
          batches.map TimestampBatch.Writer.tickCounts := by
        simpa using hcounts
      have hbatches : resultBatches = batches := batchCounts_injective hcounts'
      subst resultBatches
      exact read

theorem emitSchema_of_supported {limits : Limits} {binding : TimestampBatch.Binding}
    (zone : binding.metadata.timezone = none ∨ binding.metadata.timezone = some "UTC")
    (fields : 0 < limits.fields) (signed : Internal.schemaSize binding < 2^31)
    (cap : Internal.schemaSize binding ≤ limits.metadataBytes) :
    let frame := StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding
    frame.wf = true ∧ frame.len = 8 + Internal.schemaSize binding ∧
      emitSchema limits binding = .ok frame ∧
      TimestampStream.readSchema limits frame = .ok (binding, frame.len) := by
  have positive : 0 < Internal.schemaSize binding := by unfold Internal.schemaSize; omega
  have written : emitSchema limits binding = .ok (schemaFrame binding) := by
    apply emitSchema_of_supported_of_reader zone fields signed cap
    rw [StreamWriter.metadataPrefixWindow positive, ← schemaMetadata_size binding]
    exact Arrow.MetadataWriter.TimestampSchema.readSchema_timestamp zone fields signed cap
  exact ⟨KBytes.wf_append rfl (Arrow.MetadataWriter.TimestampSchema.schemaMetadata_wf binding),
    schemaFrame_length binding, written, emitSchema_readback written⟩

end Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer
