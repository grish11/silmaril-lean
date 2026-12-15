module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream.Defs
public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Thms
import Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.Read
import Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.Write

public section

namespace Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream

open MetadataWriter.FixedSizeBinarySchema (Declaration)
open StreamWriter (Window eos)

variable {l : Limits} {fs : List Declaration} {xs : List Batch} {input : KBytes} {t : Trace}

/-- Expose each original record window at its predecessor’s continuation.
Apply Record.ordinal to its body to locate each field node and both descriptors. -/
theorem at_record {start stop i : Nat} {rs : List Record.Result} {r : Record.Result}
    (w : Chain l.arrow.ipc input fs start rs stop) (aligned : start % 8 = 0)
    (selected : rs[i]? = some r) :
    let pos := (rs.take i).foldl (fun _ b => b.next) start
    pos % 8 = 0 ∧ r.columns.map Record.Column.field = fs ∧
      ∃ ds body, Window (Record.frame r.rows r.columns ds body) input pos ∧
        body.wf = true ∧ Record.BodyWire body.toList r.rows 0 r.columns ds ∧
        Record.Bounds l.arrow.ipc r.rows r.columns.length body.len ∧
        r.next = pos + 8 + Record.metadataSize fs.length + body.len :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.at_record w aligned selected

/-- After every witnessed record, resume at the next envelope with exactly the spent budget. -/
theorem after_prefix (p : Prefix l input t) :
    t.eosOffset % 8 = 0 ∧ read l input =
      ((drain l.arrow input t.fields (l.arrow.ipc.batches - t.records.length) t.eosOffset
        (t.records.map Record.Result.rows).sum t.records.reverse).map
        (fun (rs, stop) => Trace.mk t.fields t.schemaEnd rs stop)).mapError Failure.ipc :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.after_prefix p

/-- An explicit marker is terminal only when its eighth byte exhausts the input. -/
theorem terminal (p : Prefix l input t) (marker : Window eos input t.eosOffset) :
    read l input = if t.eosOffset + 8 = input.len then .ok t
      else .error (.ipc (.malformed .trailingBytes)) :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.terminal p marker

/-- End of input or a partial envelope after the witnessed prefix is an error. -/
theorem truncated (p : Prefix l input t) (short : input.len < t.eosOffset + 8) :
    read l input = .error (.ipc (.malformed .truncated)) :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.truncated p short

/-- Every successful read, including other accepted metadata spellings, respects all aggregate limits. -/
theorem read_limits (ok : read l input = .ok t) :
    Aggregate l t.fields.length (t.records.map Record.Result.rows) input.len ∧
      Arrow.readEnvelope l.arrow.ipc input t.eosOffset = .ok .eos ∧ t.eosOffset + 8 = input.len :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.read_limits ok

/-- Exact admission and canonical output from schema, shape, per-message and aggregate bounds. -/
theorem emit_iff {bytes : KBytes} :
    emit l fs xs = .ok bytes ↔ Admitted l fs xs ∧ bytes = wire fs xs :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.emit_iff

/-- The serialized byte cap includes schema, every record and the EOS envelope. -/
theorem extent (h : Admitted l fs xs) :
    (wire fs xs).wf = true ∧ (wire fs xs).len = byteCount fs xs ∧ (wire fs xs).len ≤ l.maxBytes :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.extent h

/-- Each zero-row batch still costs its full framed metadata. -/
theorem zero_rows (h : Admitted l fs xs) (zero : ∀ b ∈ xs, b.rows = 0) :
    (wire fs xs).len = schemaEnd fs + xs.length * (8 + Record.metadataSize fs.length) + 8 :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.zero_rows h zero

/-- Retain every batch and every cut, including any number of zero-row records. -/
theorem observations (fs : List Declaration) (xs : List Batch) :
    (expected fs xs).batches = xs ∧ (expected fs xs).records.map Record.Result.rows = xs.map Batch.rows :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.observations fs xs

/-- Canonical bytes satisfy the independent positional frame and exact terminal witnesses. -/
theorem original (h : Admitted l fs xs) :
    let input := wire fs xs
    let t := expected fs xs
    Prefix l input t ∧ Window eos input t.eosOffset ∧ t.eosOffset + 8 = input.len :=
  Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.original h

/-- Exact checked emission and native readback. No writer or parser success premise. -/
theorem roundtrip (h : Admitted l fs xs) :
    emit l fs xs = .ok (wire fs xs) ∧ read l (wire fs xs) = .ok (expected fs xs) := by
  obtain ⟨p, marker, last⟩ := original h
  exact ⟨emit_iff.mpr ⟨h, rfl⟩, by rw [terminal p marker, ite_eq_left last]⟩

/-- Even when all rows are absent, different batch lists give different byte trees. -/
theorem batches_injective {ys : List Batch} (h : Admitted l fs xs) (k : Admitted l fs ys)
    (same : wire fs xs = wire fs ys) : xs = ys := by
  have eq := Except.ok.inj ((roundtrip h).2.symm.trans (same ▸ (roundtrip k).2))
  simpa only [(observations fs xs).1, (observations fs ys).1] using congrArg Trace.batches eq

end Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream
