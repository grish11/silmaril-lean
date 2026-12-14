module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain

open Silmaril.Relational

variable {limits : Int32ByteArrayGroup.Limits} {source : Bytes}

/-- Opening binds the ordered fields independently of any chunk codec. -/
theorem open_bound {s : Snapshot.Checked} {schema : Scan.Schema String Kind}
    {root : Footer.SchemaElement} {leaves : List Footer.SchemaElement}
    (cap : source.length ≤ limits.maxFileBytes) (snapshot : Snapshot.check (Failure := Unit) limits.snapshot source = .ok s)
    (shape : s.metadata.schema = root :: leaves) (arity : root.numChildren = some (leaves.length : Int))
    (order : leaves = List.ofFn (fun i => leaf (schema.kind i)))
    (b : (i : Fin schema.width) → FlatColumn.Binding s (selection (schema.kind i)))
    (binds : ∀ i, FlatColumn.bindColumn s (selection (schema.kind i)) = .ok (b i))
    (pos : ∀ i, (b i).columnOrdinal = i.val) :
    ∃ c, Ordered.openFile limits source = .ok c ∧ c.schema = schema ∧
      ∃ eq : s = c.snapshot, c.bound = eq ▸ List.ofFn (fun i => (⟨schema.kind i, b i⟩ : Bound s)) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.open_bound cap snapshot shape arity order b binds pos

/-- Sequence the individual leaf reads without losing their positional types. -/
theorem sequenceFin_complete {ε : Type} {n : Nat} {β : Fin n → Type}
    {f : (i : Fin n) → Except ε (β i)} {g : (i : Fin n) → β i}
    (each : ∀ i, f i = .ok (g i)) : sequenceFin f = .ok g :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.sequenceFin_complete each

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.File

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits)

/-- The actual ordered reader returns the independent schema and rows in
footer order. BYTE_ARRAY cells retain their opaque bytes and nullability. -/
theorem readFile_complete (fits : file.ReaderFits) :
    Ordered.readFile limits file.bytes = .ok file.denote :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Reader.readFile_complete file fits

/-- On bytes with an eligible independent witness, the reader and the
lawful mixed relation identify exactly the same table. -/
theorem readFile_iff (fits : file.ReaderFits) (table : Silmaril.Relational.Scan.Observation String Value) :
    Ordered.readFile limits file.bytes = .ok table ↔
      V2Plain.valid limits.snapshot limits.column.framing file.bytes table := by
  rw [file.readFile_complete fits, file.valid_iff, Except.ok.injEq]
  exact eq_comm

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.File
