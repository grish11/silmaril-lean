module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module

open Silmaril.Languages.Starlark.Frontend Silmaril.Languages.Starlark.Frontend.Module

theorem normalizesLambdaWith_iff (mode : PlacementMode) (outside : mode ≠ .lambdaGenerator)
    (span : Span) (positional : List LocatedParameter)
    (keywordOnly : Option LocatedKeywordOnly) (kwargs : Option LocatedKeywordCollector) (body : CallOperand)
    (out : Except Diagnostic LoweredPlacement) :
    NormalizesLambda positional keywordOnly kwargs body out ↔
      lowerPlacementWith mode (.lambda span positional keywordOnly kwargs body) = out := by
  rw [lowerPlacement_lambda mode span positional keywordOnly kwargs body outside]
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

theorem lowerLambdaBody_of_ordinaryComprehension (span : Span) (head : ComprehensionHead CallOperand)
    (target : TargetPattern ⊕ CallOperand) (iterable : CallOperand) (clauses : List (ComprehensionClause CallOperand))
    (out : Silmaril.Languages.Starlark.Modules.Resolve.CompExpr × List ApplicationSpans)
    (normalized : lowerComprehension head target iterable clauses = .ok out) :
    lowerLambdaBody (.comprehension span head target iterable clauses) = .ok (.inr out.1, out.2) := by
  change lowerPlacementWith .lambdaBody (.comprehension span head target iterable clauses) = _
  have refusal : lowerOperand (.comprehension span head target iterable clauses) =
      .error ⟨.unsupported .comprehensionPosition, span⟩ := by rw [lowerOperand.eq_def] <;> rfl
  simp [lowerPlacementWith.eq_def, refusal, normalized, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Starlark.Frontend.Module
