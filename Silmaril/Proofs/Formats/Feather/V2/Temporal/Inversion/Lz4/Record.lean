module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Tables
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Record
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Thms
import Silmaril.Formats.Arrow.MixedFlat.Timestamp.Thms
import Silmaril.Formats.Feather.V2.Temporal.Reader.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V1 (FBTable)

private theorem step {α β ε : Type} {x : Except ε α} {k : α → Except ε β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

private theorem unmap {α ε δ : Type} {x : Except ε α} {wrap : ε → δ} {a : α}
    (h : x.mapError wrap = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

-- A default scalar is allowed only inside a present BodyCompression table.
private theorem compression {s : KBytes} {t : Table}
    (h : BodyCompression.checkCompression 0 s t = .ok ()) :
    ∃ c : FBTable, RefField s (layout t) 3 (some c.start) ∧ TableAt s c ∧ c.slots ≤ 2 ∧
      ScalarField s c 0 1 0 ∧ ScalarField s c 1 1 0 := by
  obtain ⟨ct, read, h⟩ := step h
  cases ct with
  | none => contradiction
  | some c =>
    obtain ⟨codec, ch, h⟩ := step h
    split at h <;> try contradiction
    rename_i cz
    obtain ⟨method, mh, h⟩ := step h
    split at h <;> try contradiction
    rename_i mz
    rw [not_not.mp cz] at ch
    rw [not_not.mp mz] at mh
    obtain ⟨p, ref, h⟩ := bind_ok (unmap read)
    obtain ⟨opt, tbl, h⟩ := bind_ok h
    cases opt with
    | none => cases Except.ok.inj h
    | some _ =>
      obtain ⟨⟨⟩, slots, h⟩ := bind_ok h
      cases Option.some.inj (Except.ok.inj h)
      cases p with
      | none => cases Except.ok.inj tbl
      | some pos =>
        cases eq : table s pos <;> simp [Option.mapM, eq] at tbl
        subst c
        obtain ⟨rfl, child⟩ := table_at eq
        exact ⟨_, link ref (table_inside child), child, shape slots, number (unmap ch), number (unmap mh)⟩

public theorem metadata {ipc : Limits} {fields : List Field} {s : KBytes} {rec : RecordBatch} {len : Nat}
    (read : BodyCompression.readLz4Metadata ipc fields s = .ok ⟨rec, len⟩) :
    Nonempty (Metadata.Lz4.BatchAt ipc s rec len) ∧ fields.length ≤ ipc.fields ∧
      rec.nodes.length = fields.length ∧ rec.buffers.length = (fields.map fun f => f.type.bufferCount).sum := by
  obtain ⟨⟨tag, payload, size⟩, head, h⟩ := step read
  dsimp only at h
  split at h <;> try contradiction
  rename_i kind
  have parts := unmap head
  unfold BodyCompression.compressedMessageParts at parts
  split at parts <;> try contradiction
  rw [not_not.mp kind] at parts
  obtain ⟨msg, eq⟩ := message parts
  obtain ⟨vectors, hdr, h⟩ := step h
  split at h <;> try contradiction
  rename_i caps
  split at h <;> try contradiction
  rename_i count
  obtain ⟨⟨⟩, comp, h⟩ := step h
  obtain ⟨⟨⟩, variadic, h⟩ := step h
  split at h <;> try contradiction
  rename_i arity
  obtain ⟨ns, nodes, h⟩ := step h
  obtain ⟨bs, buffers, h⟩ := step h
  cases Except.ok.inj h
  obtain ⟨⟨⟩, slots, hdr⟩ := bind_ok (unmap hdr)
  obtain ⟨rows, rowWord, hdr⟩ := bind_ok hdr
  obtain ⟨⟨⟩, signed, hdr⟩ := bind_ok hdr
  split at hdr <;> try contradiction
  rename_i cap
  obtain ⟨⟨nf, nc⟩, nv, hdr⟩ := bind_ok hdr
  obtain ⟨⟨bf, bc⟩, bv, hdr⟩ := bind_ok hdr
  cases Except.ok.inj hdr
  have nsAt := mapped (unmap nodes)
  have bsAt := mapped (unmap buffers)
  have ncEq : nc = ns.length := by simpa using nsAt.length_eq
  have bcEq : bc = bs.length := by simpa using bsAt.length_eq
  subst nc
  subst bc
  have width : fields.length ≤ ipc.fields ∧ ns.length ≤ ipc.fields := by simpa using caps
  obtain ⟨c, ref, ct, small, cz, mz⟩ := compression comp
  refine ⟨?_, width.1, not_not.mp count, not_not.mp arity⟩
  exact ⟨⟨msg, eq.symm ▸ shape slots, eq.symm ▸ number rowWord, of_decide_eq_true (checked signed),
    Nat.le_of_not_gt cap, nf, bf, eq.symm ▸ elements nv, eq.symm ▸ elements bv, c, eq.symm ▸ ref,
    ct, small, cz, mz, eq.symm ▸ empty (unmap variadic),
    List.Forall₂.imp (fun _ _ h => node h) nsAt, List.Forall₂.imp (fun _ _ h => buffer h) bsAt⟩⟩

open BodyCompression.Lz4Frame (Expanded BodyWire)

variable {codec : BodyCompression.Lz4Frame.Limits} {body : KBytes}

-- Expansion already has a byte-level soundness theorem. Additionally
-- recover the tree guard from preflight, before any buffer was decoded.
public theorem expanded {len : Nat} {ds : List Buffer} {out : List Expanded}
    (h : BodyCompression.Lz4Frame.readBody codec len body ds = .ok out) :
    BodyWire codec len body ds out ∧ BodyCompression.Internal.compactSource 32 body = true := by
  refine ⟨BodyCompression.Lz4Frame.readBody_sound h, ?_⟩
  obtain ⟨_, prep, _⟩ := step h
  unfold BodyCompression.Lz4Frame.Internal.prepare at prep
  split at prep <;> try contradiction
  split at prep <;> try contradiction
  obtain ⟨_, _, prep⟩ := step prep
  split at prep <;> first | contradiction | exact not_not.mp (by assumption)

private theorem logical_bound {l : ObservationLimits} {fs : List MixedFlat.Field}
    {m : MixedFlat.Metadata} {p : MixedFlat.Plan fs m body}
    (h : MixedFlat.bindBatch {observation := l} fs m body = .ok p) : body.len ≤ l.ipc.bodyBytes := by
  by_contra large
  simp [MixedFlat.bindBatch, p.source, p.extent, Nat.lt_of_not_ge large] at h
  split at h <;> contradiction

public theorem record {limits : ObservationLimits} {schema : SchemaReader.Schema} {prior : Nat}
    {msg : KBytes} {batch : MixedFlat.Timestamp.Batch}
    (read : MixedDay.Lz4.readRecord limits codec schema prior msg body = .ok batch) :
    Nonempty (MixedDay.Lz4.RecordAt limits codec schema prior msg body batch) ∧
      BodyCompression.Internal.compactSource 32 body = true := by
  unfold MixedDay.Lz4.readRecord at read
  dsimp only at read
  split at read <;> try contradiction
  rename_i little
  split at read <;> try contradiction
  rename_i width
  obtain ⟨fields, bound, read⟩ := step read
  obtain ⟨⟨rec, len⟩, parsed, read⟩ := step read
  split at read <;> try contradiction
  rename_i physical
  obtain ⟨_, paid, read⟩ := step read
  obtain ⟨out, decoded, read⟩ := step read
  have binding := MixedDay.Reader.bindings.mp (unmap bound)
  obtain ⟨⟨hdr⟩, _, nodes, arity⟩ := metadata (unmap parsed)
  have decoded := unmap decoded
  obtain ⟨wire, compact⟩ := expanded decoded
  have extent : len = body.len := wire.extent
  subst len
  have budget := unmap paid
  unfold Body.checkBudget at budget
  split at budget <;> try contradiction
  rename_i rows
  split at budget <;> try contradiction
  rename_i cells
  -- The native output itself supplies the independent buffer witnesses.
  -- Identify the same repacked windows before recovering column evidence.
  obtain ⟨xs, same, _, _, parts, _, _⟩ := MixedDay.Lz4.expand wire compact
  cases Except.ok.inj (decoded.symm.trans same)
  rw [parts] at read
  let p := MixedDay.Lz4.packed body out
  have slots : MixedFlat.Timestamp.readParsed limits fields {rec with buffers := p.1} p.2.len p.2 =
      .ok batch := unmap read
  obtain ⟨plan, admitted, height, cols⟩ := MixedFlat.Timestamp.readParsed_wire slots
  exact ⟨⟨{
    fields := fields, little := not_not.mp little, width := Nat.le_of_not_gt width, binding := binding,
    record := rec, metadata := hdr, nodes := by simpa using nodes, arity := arity,
    physicalLimit := Nat.le_of_not_gt physical, rowLimit := Nat.le_of_not_gt rows,
    cellLimit := Nat.le_of_not_gt cells, expanded := out, wire := wire,
    logicalLimit := (MixedDay.Lz4.packed_length wire compact).symm.le.trans (logical_bound admitted),
    assignment := plan.assignment, rows := height, columns := Reader.readColumns_sound cols }⟩, compact⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4
