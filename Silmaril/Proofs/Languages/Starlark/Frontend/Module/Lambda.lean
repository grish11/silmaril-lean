module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module

open Silmaril.Languages.Starlark.Frontend Silmaril.Languages.Starlark.Frontend.Module

theorem normalizesLambdaWith_iff (allowComprehensions : Bool) (span : Span) (positional : List LocatedParameter)
    (keywordOnly : Option LocatedKeywordOnly) (kwargs : Option LocatedKeywordCollector) (body : CallOperand)
    (out : Except Diagnostic LoweredPlacement) :
    NormalizesLambda positional keywordOnly kwargs body out ↔
      lowerPlacementWith allowComprehensions (.lambda span positional keywordOnly kwargs body) = out := by
  rw [lowerPlacement_lambda]
  constructor
  · intro h
    cases h <;> simp [lowerLambdaWith, *, bind, Except.bind, pure, Except.pure]
  · rintro rfl
    cases header : lowerLambdaHeader positional keywordOnly kwargs with
    | error error => simpa [lowerLambdaWith, header, bind, Except.bind] using
        (NormalizesLambda.headerError (body := body) header)
    | ok lowered =>
      obtain ⟨params, calls⟩ := lowered
      cases loweredBody : lowerLambdaBody body with
      | error error => simpa [lowerLambdaWith, header, loweredBody, bind, Except.bind] using
          (NormalizesLambda.bodyError header loweredBody)
      | ok value => simpa [lowerLambdaWith, header, loweredBody, bind, Except.bind, pure, Except.pure] using
          (NormalizesLambda.emit header loweredBody)

end Silmaril.Proofs.Languages.Starlark.Frontend.Module
