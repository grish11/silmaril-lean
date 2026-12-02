module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Let.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem layout_let_extract (instr : LayoutInstructionJudgment Γ) (tail : LetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ)
    (checked : instr.Valid GF) (body : (tail.layoutJudgment instr C frame).Valid GF)
    (extract : ∀ env : Env GF Γ,
      TypeCtxExtractCtx (instr.external.interp env) (instr.localLifetimes.interp env)
        (instr.input.interp env) (input.interp env) (frame.interp env)) :
    (instr.letBody tail C input).Valid GF := by
  intro env
  let E := instr.external.interp env
  let L := instr.localLifetimes.interp env
  change ⊢ typedBody E L (C.interp env) (input.interp env)
    (.letIn tail.binder (instr.code.interp env) (tail.interp env))
  iapply type_let E L (C.interp env) (input.interp env) (frame.interp env) (instr.input.interp env)
    (fun result => instr.output.interp (env.extend (s := .val) result))
    tail.binder (instr.code.interp env) (tail.interp env)
    (tail.interp_closed env) (checked env) (extract env) $$ []
  iintro %result
  change ⊢ typedBody E L (C.interp env)
    (instr.output.interp (env.extend (s := .val) result) ++ frame.interp env)
    (Expr.substBinder tail.binder result.toExpr (tail.interp env))
  have typed := body.instantiate (env.extend (s := .val) result)
  have unfoldAppend (T U : LayoutResources (.val :: Γ)) (extended : Env GF (.val :: Γ)) :
      (T ++ U).interp extended = T.interp extended ++ U.interp extended := List.map_append
  simpa only [E, L, LayoutBodyJudgment.at, LetTail.layoutJudgment, Edges.interp_subst,
    LocalLifetimes.interp_subst, LayoutContinuations.interp, List.map_map, Function.comp_def,
    LayoutContinuation.interp_subst, unfoldAppend, LayoutResources.interp_subst,
    Substitution.environment_weakenVal, LayoutCode.interp, LetTail.interp_result] using typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
