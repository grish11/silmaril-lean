module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutInclusion
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortLayoutInclusionSubst

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
variable {E : Edges Γ} {L : LocalLifetimes Γ}

theorem LayoutIncl.interp {T U : LayoutResources Γ} (derivation : LayoutIncl E L T U) (env : Env GF Γ) :
    TypeCtxIncl (E.interp env) (L.interp env) (T.interp env) (U.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_incl_interp derivation env

theorem LayoutExtract.interp {input T rest : LayoutResources Γ}
    (derivation : LayoutExtract E L input T rest) (env : Env GF Γ) :
    TypeCtxExtractCtx (E.interp env) (L.interp env) (input.interp env) (T.interp env) (rest.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_extract_interp derivation env

theorem LayoutIncl.subst {T U : LayoutResources Γ} (derivation : LayoutIncl E L T U)
    (σ : Substitution Γ Δ) :
    LayoutIncl (E.replace σ) (L.replace σ) (T.subst σ) (U.subst σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.layout_incl_subst derivation σ

theorem LayoutExtract.subst {input T rest : LayoutResources Γ}
    (derivation : LayoutExtract E L input T rest) (σ : Substitution Γ Δ) :
    LayoutExtract (E.replace σ) (L.replace σ) (input.subst σ) (T.subst σ) (rest.subst σ) := by
  have checked := LayoutIncl.subst derivation σ
  simpa only [LayoutExtract, LayoutResources.subst, List.map_append] using checked

/-- Interpret an inclusion after substituting the whole mixed context. -/
theorem LayoutIncl.interp_subst {T U : LayoutResources Γ} (derivation : LayoutIncl E L T U)
    (σ : Substitution Γ Δ) (env : Env GF Δ) :
    TypeCtxIncl ((E.replace σ).interp env) ((L.replace σ).interp env)
      ((T.subst σ).interp env) ((U.subst σ).interp env) := by
  simpa only [Edges.interp_subst, LocalLifetimes.interp_subst, LayoutResources.interp_subst] using
    derivation.interp (σ.environment env)

theorem LayoutExtract.interp_subst {input T rest : LayoutResources Γ}
    (derivation : LayoutExtract E L input T rest) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    TypeCtxExtractCtx ((E.replace σ).interp env) ((L.replace σ).interp env)
      ((input.subst σ).interp env) ((T.subst σ).interp env) ((rest.subst σ).interp env) := by
  simpa only [Edges.interp_subst, LocalLifetimes.interp_subst, LayoutResources.interp_subst] using
    derivation.interp (σ.environment env)

/-- Extract the next argument from the previous argument's residual context. -/
theorem LayoutExtract.cons {entry : LayoutResource Γ} {input T middle rest : LayoutResources Γ}
    (head : LayoutExtract E L [entry] T middle) (tail : LayoutExtract E L input middle rest) :
    LayoutExtract E L (entry :: input) T rest :=
  LayoutIncl.trans head (.frameLeft [entry] tail)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
