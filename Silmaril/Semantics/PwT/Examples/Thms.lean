module

public import Silmaril.Semantics.PwT.Examples.Defs
public import Silmaril.Semantics.PwT.Sequence.Thms
import Silmaril.Proofs.Semantics.PwT.Examples

public section

namespace Silmaril.Semantics.PwT

theorem literal_complete (es : List Event) (α : ThreadId) (x : Loc) (v : Value) :
    (literalWrites es α x v).Complete :=
  Proofs.Semantics.PwT.literal_complete es α x v

theorem literal_store (e : Event) (α : ThreadId) (x : Loc) (v : Value) :
    Denotes α (.write x .relaxed (.val v)) (literalWrites [e] α x v) :=
  Proofs.Semantics.PwT.literal_store e α x v

theorem optionalLiteral_write (e : Event) (α : ThreadId) (x : Loc) (v : Value) (present : Bool) :
    Write (optionalLiteral e α x v present) α x (.val v) .relaxed (fun _ => v) :=
  Proofs.Semantics.PwT.optionalLiteral_write e α x v present

/-- §4.4. Two equal literal writes can coalesce into one occurrence. -/
theorem repeated_store_coalesces (e : Event) (α : ThreadId) (x : Loc) (v : Value) :
    Denotes α (.seq (.write x .relaxed (.val v)) (.write x .relaxed (.val v)))
      (literalWrites [e] α x v) :=
  Proofs.Semantics.PwT.repeated_store_coalesces e α x v

/-- The same program also admits two distinct ordered writes. A single
WRITE cannot admit this model because both preconditions are true. -/
theorem repeated_store_separates (α : ThreadId) (x : Loc) (v : Value) :
    Denotes α (.seq (.write x .relaxed (.val v)) (.write x .relaxed (.val v)))
      (literalWrites [0, 1] α x v) ∧
      ¬ Denotes α (.write x .relaxed (.val v)) (literalWrites [0, 1] α x v) :=
  Proofs.Semantics.PwT.repeated_store_separates α x v

end Silmaril.Semantics.PwT
