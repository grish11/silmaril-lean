module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.FunctionRecursive

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Capture-free frozen
[`type_rec`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L399-422).
The body premise is specialized to the recursive value that the CPS beta
step installs for self. Löb induction supplies its guarded function entry. -/
theorem type_rec_closed {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (fp : A → FunctionParams GF n) (self ret : String) (params : Vector Binder n) (body : Expr)
    (closed : body.Closed (Binder.names (.named self :: .named ret :: params.toList)))
    (typed : ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n),
      let f := Value.recursive (.named self) (.named ret :: params.toList) body closed;
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (.hasty f.toExpr (functionOwnership fp) :: functionInputs (fp x) args)
        (functionBody (.named self) (.named ret) params body closed k args)) :
    ⊢ typedInstruction E L [] (.recursive (.named self) (.named ret :: params.toList) body)
      (fun v => [.hasty v.toExpr (functionOwnership fp)]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_rec_closed E L fp self ret params body closed typed

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
