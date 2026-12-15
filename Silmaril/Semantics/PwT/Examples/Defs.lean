module

public import Silmaril.Semantics.PwT.Sequence.Defs

/-! # Repeated literal writes, The Leaky Semicolon §4.4 -/

@[expose] public section

namespace Silmaril.Semantics.PwT

/-- A single unconditional write or several such occurrences ordered by name. -/
def literalWrites (es : List Event) (α : ThreadId) (x : Loc) (v : Value) : Model :=
  Model.ofNamed es (fun _ => ⟨.store .plain .relaxed x v, α⟩)
    Nat.lt Nat.lt_irrefl Nat.lt_trans (fun _ => .tt) (fun _ => writePT x (.val v) .tt) .tt

/-- A relaxed literal WRITE with either one named event or none.
The latter updates x and clears Qx even though it cannot terminate. -/
def optionalLiteral (e : Event) (α : ThreadId) (x : Loc) (v : Value) (present : Bool) : Model :=
  if present then literalWrites [e] α x v else
    { Model.init with transform := fun _ => writePT x (.val v) .ff, termination := .ff }

end Silmaril.Semantics.PwT
