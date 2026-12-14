module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Frame
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Writer.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
open Arrow.RecursiveSchema.Writer (Budget checkSize planWith planFields planFieldWith)
open Arrow.RecursiveSchema.Writer.Wire (fieldPrefixSize schemaPrefixSize)
open Arrow.RecursiveSchema.Binary.Stream.Writer (serialize serializeBatch serializeSchema)

variable {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

private def cost (f : String × WholeFile.Kind) := fieldPrefixSize f.1 0

private theorem check {n : Nat} (small : n < 2^31) (cap : n ≤ ipc.schema.ipc.metadataBytes) :
    checkSize ipc.schema n = .ok () := by
  simp only [checkSize, Nat.not_le.mpr small, Nat.not_lt.mpr cap, ↓reduceIte]

private theorem fields (fs : List (String × WholeFile.Kind)) (b : Budget)
    (depth : fs ≠ [] → 0 < ipc.schema.depth) (room : b.fields + fs.length ≤ ipc.schema.ipc.fields)
    (small : b.bytes + (fs.map cost).sum < 2^31) (cap : b.bytes + (fs.map cost).sum ≤ ipc.schema.ipc.metadataBytes) :
    planFields (planFieldWith id ipc.schema ipc.schema.depth) (fs.map Binary.field) b =
      .ok ⟨b.fields + fs.length, b.bytes + (fs.map cost).sum⟩ := by
  induction fs generalizing b with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.length_cons, List.sum_cons] at room small cap
    have field : b.fields < ipc.schema.ipc.fields := by omega
    have size := check (ipc := ipc) (n := b.bytes + cost f) (by omega) (by omega)
    let next : Budget := ⟨b.fields + 1, b.bytes + cost f⟩
    have fuel := depth (by simp)
    have one : planFieldWith id ipc.schema ipc.schema.depth (Binary.field f) b = .ok next := by
      cases d : ipc.schema.depth with
      | zero => omega
      | succ d =>
        obtain ⟨name, k⟩ := f
        cases k <;> simp [planFieldWith, planFields, Binary.field, Arrow.RecursiveSchema.Writer.kindArity,
          Arrow.RecursiveSchema.validArity, Nat.not_le.mpr field, cost, next, bind, Except.bind] at size ⊢ <;> rw [size]
    have more := ih next (fun _ => fuel) (by dsimp [next]; omega) (by dsimp [next]; omega) (by dsimp [next]; omega)
    simp only [List.map_cons, planFields, one, bind, Except.bind, more, List.length_cons, List.sum_cons]
    simp [next, Nat.add_assoc, Nat.add_comm 1]

variable {s : Scan.Schema String WholeFile.Kind}

public theorem serialize_schema (q : Scan.Projection s)
    (width : q.width ≤ ipc.schema.ipc.fields) (depth : q.width > 0 → ipc.schema.depth > 0)
    (metadata : schemaSize q ≤ ipc.schema.ipc.metadataBytes) (signed : schemaSize q < 2^31) :
    serializeSchema ipc.schema (Binary.schema q) = .ok (header q) := by
  let fs := List.ofFn fun j => s.kind (q.index j)
  have len : fs.length = q.width := List.length_ofFn
  have eq : (Binary.schema q).fields = fs.map Binary.field := by simp [Binary.schema, fs, Function.comp_def]
  have size : schemaSize q = schemaPrefixSize q.width + (fs.map cost).sum := by
    simp [schemaSize, fs, cost, Function.comp_def]
  have small := size ▸ signed
  have cap := size ▸ metadata
  have first := check (ipc := ipc) (n := schemaPrefixSize q.width) (by omega) (by omega)
  have rest := fields (ipc := ipc) fs ⟨0, schemaPrefixSize q.width⟩
    (fun h => depth (len ▸ List.length_pos_iff.mpr h)) (by simpa [len] using width) small cap
  simp only [serializeSchema, Arrow.RecursiveSchema.Writer.serializeFrameWith, planWith, eq, List.length_map,
    len, first, rest, bind, Except.bind, pure, Except.pure, header, size]

public theorem serialize_groups (q : Scan.Projection s) {groups : List (Scan.Columns s WholeFile.Value)}
    (slots : ∀ g ∈ groups, Binary.RequiredSlots q g) (caps : Bounds ipc q groups) :
    serialize ipc (Binary.schema q) (groups.map (Binary.batch q)) = .ok (wire q groups) := by
  have records (gs : List (Scan.Columns s WholeFile.Value)) (sub : gs ⊆ groups) (n : Nat) :
      Arrow.RecursiveSchema.Stream.Writer.writeRecordsWith (serializeBatch ipc (Binary.schema q)) n
        (gs.map (Binary.batch q)) = .ok (gs.map fun g => frame g.rowCount (columns q g)) := by
    induction gs generalizing n with
    | nil => rfl
    | cons g gs ih =>
      have mem := sub List.mem_cons_self
      have ok := serialize_record q g (slots g mem) (caps.records g mem)
      simp only [List.map_cons, Arrow.RecursiveSchema.Stream.Writer.writeRecordsWith, ok,
        ih (fun _ h => sub (List.mem_cons_of_mem _ h)), Except.map]
  have head := serialize_schema q caps.fields caps.depth caps.metadata caps.signedMetadata
  simp only [serialize, List.length_map, Nat.not_lt.mpr caps.batches, ↓reduceIte, head,
    records groups (by simp), Except.mapError, bind, Except.bind, pure, Except.pure, wire]

variable {limits : Int32ByteArrayGroup.Limits} (file : File limits)

open RecursiveSchema.Tree.Physical.Rows.Events (Signature)
open RecursiveSchema.Tree.Physical.Rows.Events.ToIpc (convert)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit agrees)

public theorem convert_serialized {caps : RecursiveSchema.Tree.Physical.Limits}
    (eligible : Physical.Open.Eligible file caps)
    (selection : (source : Signature) → Scan.Projection source)
    (bounds : Bounds ipc (Physical.Batch.request (selection (Physical.Batch.signature file.schema))) file.groups) :
    let q := Physical.Batch.request (selection (Physical.Batch.signature file.schema))
    let bytes := wire q file.groups
    convert limits.snapshot caps ipc file.bytes selection =
      match Arrow.RecursiveSchema.Binary.Stream.read ipc bytes with
      | .error cause => .error (.writer (.readback cause))
      | .ok trace =>
        if agrees ipc.schema.depth (Binary.schema q) (file.groups.map (Binary.batch q)) trace then .ok bytes
        else .error (.writer .readbackMismatch) := by
  dsimp only
  rw [Physical.Join.convert_eq eligible, emit, serialize_groups _ (Binary.requiredSlots file _) bounds]
  simp only [bind, Except.bind]
  cases Arrow.RecursiveSchema.Binary.Stream.read ipc (wire _ file.groups) with
  | error => rfl
  | ok trace => simp only [Except.mapError]; split_ifs <;> rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
