module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join

open RecursiveSchema
open Tree.Physical.Rows (Payload)

/-- A flat slot starts a row. An absent word denotes an optional null.
A present word has the declared kind, regardless of its byte length. -/
inductive Fits (leaf : Repeated.Leaf Tree.Physical.Kind) : ListPath.Rows.Atom Payload → Prop
  | null (optional : leaf.site.nullable = true) : Fits leaf ⟨0, 0, none⟩
  | present (word : Payload) (typed : word.kind = leaf.kind) :
      Fits leaf ⟨0, leaf.site.nullable.toNat, some word⟩

/-- One addressed slot per row at this physical position. -/
def Column (rows : Nat) (leaf : Repeated.Leaf Tree.Physical.Kind) (tape : Tree.Occurrences.Tape Payload) : Prop :=
  tape.slots.size = rows ∧ ∀ a ∈ tape.atoms, Fits leaf a

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Join
