module

public import Silmaril.Semantics.PwT.Sequence.Defs

/-! # Repeated literal writes, The Leaky Semicolon §4.4 -/

@[expose] public section

namespace Silmaril.Semantics.PwT

/-- A single unconditional write or several such occurrences ordered by name. -/
def literalWrites (es : List Event) (α : ThreadId) (x : Loc) (v : Value) : Model :=
  Model.ofNamed es (fun _ => ⟨.store .plain .relaxed x v, α⟩)
    Nat.lt Nat.lt_irrefl Nat.lt_trans (fun _ => .tt) (fun _ => writePT x (.val v) .tt) .tt

end Silmaril.Semantics.PwT
