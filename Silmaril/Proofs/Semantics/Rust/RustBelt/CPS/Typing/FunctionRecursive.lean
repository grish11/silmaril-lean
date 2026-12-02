module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem type_rec_closed {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (fp : A → FunctionParams GF n) (self ret : String) (params : Vector Binder n) (body : Expr)
    (closed : body.Closed (Binder.names (.named self :: .named ret :: params.toList)))
    (typed : ∀ (x : A) (κ : Lft) (k : Value) (args : Vector Value n),
      let f := Value.recursive (.named self) (.named ret :: params.toList) body closed;
      ⊢ typedBody ((fp x).external κ) [(κ, [])] [returnCont κ k (packedBox (fp x).result)]
        (.hasty f.toExpr (functionOwnership fp) :: functionInputs (fp x) args)
        (functionBody (.named self) (.named ret) params body closed k args)) :
    ⊢ typedInstruction E L [] (.recursive (.named self) (.named ret :: params.toList) body)
      (fun v => [.hasty v.toExpr (functionOwnership fp)]) := by
  let f := Value.recursive (.named self) (.named ret :: params.toList) body closed
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  iapply wp_value (show Language.IntoVal
    (.recursive (.named self) (.named ret :: params.toList) body) f from ⟨rfl⟩)
  iframe Hpool HL
  iapply (type_ctx_value tid f (functionOwnership fp)).mpr
  ihave Hown : functionOwnership fp tid [f] $$ []
  · iloeb as IH
    iunfold functionOwnership
    iexists (.named self), (.named ret), params, body, closed
    isplit
    · ipureintro
      rfl
    inext
    iintro %x %κ %k %args !>
    iunfold typedBody
    iintro %receiver HLft HE Hpool HL HC HT
    have checked := typed x κ k args
    unfold typedBody at checked
    iapply checked $$ %receiver HLft HE Hpool HL HC [HT]
    isimp only [typeCtx]
    iframe HT
    isimp only [typeCtxEntry]
    iexists f
    isplit
    · ipureintro
      change f.toExpr.toValue = some f
      exact toValue_toExpr f
    · have send : functionOwnership fp tid [f] = functionOwnership fp receiver [f] := rfl
      isimp only [← send]
      iexact IH
  iexact Hown

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
