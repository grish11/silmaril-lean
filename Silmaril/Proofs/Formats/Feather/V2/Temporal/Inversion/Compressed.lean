module

public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Tables
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Record
import Silmaril.Formats.Arrow.MixedFlat.Timestamp.Thms
import Silmaril.Formats.Feather.V2.Temporal.Reader.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Compressed

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V1 (FBTable)

public theorem step {α β ε : Type} {x : Except ε α} {k : α → Except ε β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

public theorem unmap {α ε δ : Type} {x : Except ε α} {wrap : ε → δ} {a : α}
    (h : x.mapError wrap = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

-- A default scalar is allowed only inside a present BodyCompression table.
private theorem compression {codecId : Nat} {s : KBytes} {t : Table}
    (h : BodyCompression.checkCompression codecId s t = .ok ()) :
    ∃ c : FBTable, RefField s (layout t) 3 (some c.start) ∧ TableAt s c ∧ c.slots ≤ 2 ∧
      ScalarField s c 0 1 codecId ∧ ScalarField s c 1 1 0 := by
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

public theorem metadata {codecId : Nat} {ipc : Limits} {fields : List Field} {s : KBytes} {rec : RecordBatch} {len : Nat}
    (read : BodyCompression.readMetadataWith codecId ipc fields s = .ok ⟨rec, len⟩) :
    Nonempty (Metadata.Lz4.BatchAt ipc s rec len codecId) ∧ fields.length ≤ ipc.fields ∧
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

public theorem budget {l : ObservationLimits} {n rows : Nat} {u : Unit}
    (h : Body.checkBudget l n rows = .ok u) :
    rows ≤ l.totalRows ∧ n * rows ≤ l.totalCells := by
  unfold Body.checkBudget at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact ⟨Nat.le_of_not_gt (by assumption), Nat.le_of_not_gt (by assumption)⟩

variable {body : KBytes}

private theorem logical_bound {l : ObservationLimits} {fs : List MixedFlat.Field}
    {m : MixedFlat.Metadata} {p : MixedFlat.Plan fs m body}
    (h : MixedFlat.bindBatch {observation := l} fs m body = .ok p) : body.len ≤ l.ipc.bodyBytes := by
  by_contra large
  simp [MixedFlat.bindBatch, p.source, p.extent, Nat.lt_of_not_ge large] at h
  split at h <;> contradiction

-- Both codecs use the same column reader on the aligned logical body.
public theorem logical {l : ObservationLimits} {fs : List MixedFlat.Timestamp.Field}
    {rec : RecordBatch} {t : MixedFlat.Timestamp.Batch}
    (h : MixedFlat.Timestamp.readParsed l fs rec body.len body = .ok t) :
    ∃ a : MixedFlat.Assignment rec.rowCount (fs.map MixedFlat.Timestamp.Field.layout) rec.nodes [] rec.buffers,
      body.len ≤ l.ipc.bodyBytes ∧ t.rowCount = rec.rowCount ∧ ColumnsWire body fs a.groups t.columns := by
  obtain ⟨plan, admitted, height, cols⟩ := MixedFlat.Timestamp.readParsed_wire h
  exact ⟨plan.assignment, logical_bound admitted, height, Reader.readColumns_sound cols⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Compressed
