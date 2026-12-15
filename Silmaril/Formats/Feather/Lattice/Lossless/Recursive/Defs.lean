module

public import Silmaril.Formats.Feather.V2.Recursive.File.Traversal.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Recursive.Typing

/-! Eager typed events for the signed recursive, uncompressed little-endian
IPC V5 file profile. The position's type is the entire Field declaration. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Recursive

open Arrow.RecursiveSchema (Field Schema)
open Arrow.RecursiveSchema.Batch (Limits)
open Arrow.RecursiveSchema.Stream.Events (Signature Value signature ofBatch)
open V2.Recursive.File (Selected)
open V2.Recursive.File.Traversal (Counts Failure)

abbrev Trace (sig : Signature) := Arrow.Events.Trace sig Value Failure
abbrev Events := Arrow.Events.EventStream (Option String) Value Failure

def Typed (fs : List Field) (xs : List Selected) : Prop :=
  ∀ x ∈ xs, x.observation.rows.length = x.observation.rowCount ∧
    ∀ row ∈ x.observation.rows, Arrow.RecursiveSchema.Batch.Rows.RowFits fs row

def trace (fs : List Field) (xs : List Selected) (h : Typed fs xs) : Trace (signature fs) :=
  ⟨xs.attach.map (fun x => ofBatch fs x.val.observation (h x.val x.property).2), .eos⟩

/-- Publish a complete typed trace only after traversal succeeds.
A native failure, including any completed prefix, remains an outer error. -/
def eager (limits : Limits) (cap : Counts) (input : KBytes) : Events :=
  match src : V2.Recursive.File.Traversal.read limits cap input with
  | .error e => .error e
  | .ok out => .ok ⟨signature out.schema.fields, trace out.schema.fields out.batches
      (by exact Proofs.Formats.Feather.Lattice.Lossless.Recursive.read_typed src)⟩

def flat (xs : List Selected) : List Arrow.RecursiveSchema.Batch.Rows.Row :=
  xs.flatMap fun x => x.observation.rows

/-- Independent global index, physical and logical record evidence and all
three cumulative caps. Neither a successful traversal nor a trace is assumed. -/
def Admitted (limits : Limits) (cap : Counts) (input : KBytes) (schema : Schema)
    (xs : List Selected) : Prop :=
  ∃ bs, Nonempty (V2.Recursive.Position.IndexAt limits.schema input schema bs) ∧
    V2.Recursive.File.Traversal.Ordered limits schema input bs xs ∧
    V2.Recursive.File.Traversal.Fits cap (V2.Recursive.File.Traversal.total xs)

end Silmaril.Formats.Feather.Lattice.Lossless.Recursive
