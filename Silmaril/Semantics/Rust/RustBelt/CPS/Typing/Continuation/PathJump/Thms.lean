module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Continuation.PathJump

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris

variable {GF : BundledGFunctors} [TypeG GF]

/-- Evaluate the actual path arguments before the frozen value jump.
An existing hasty entry certifies evaluation while retaining its ownership
for the instantiated input inclusion. -/
theorem type_jump_paths (E : ExternalCtx) (C : ContCtx GF) (x : ContCtxEntry GF)
    (paths : Vector Expr x.arity) {T : TypeCtx GF}
    (known : ∀ i : Fin x.arity,
      (∃ v : Value, evalPath paths[i.val] = some v) ∨ (∃ own, .hasty paths[i.val] own ∈ T))
    (member : x ∈ C)
    (inputs : ∀ values : Vector Value x.arity, (∀ i : Fin x.arity, evalPath paths[i.val] = some values[i.val]) →
      TypeCtxIncl E x.lifetimes T (x.inputs values)) :
    ⊢ typedBody E x.lifetimes C T (.app x.continuation.toExpr paths.toList) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_jump_paths E C x paths known member inputs

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
