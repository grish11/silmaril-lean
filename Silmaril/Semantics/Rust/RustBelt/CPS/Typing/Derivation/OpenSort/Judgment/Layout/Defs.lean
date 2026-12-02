module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI Borrow

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Widths in source resource descriptions. Type size is read in the
current sorted valuation, including for an outer type variable. -/
inductive LayoutWidth (Γ : List VarSort) where
  | cells : Nat → LayoutWidth Γ
  | sizeOf : Ty Γ → LayoutWidth Γ
  | add : LayoutWidth Γ → LayoutWidth Γ → LayoutWidth Γ
  | sub : LayoutWidth Γ → LayoutWidth Γ → LayoutWidth Γ

noncomputable def LayoutWidth.interp (env : Env GF Γ) : LayoutWidth Γ → Nat
  | .cells n => n
  | .sizeOf ty => (ty.interp env).ty.size
  | .add a b => a.interp env + b.interp env
  | .sub a b => a.interp env - b.interp env

def LayoutWidth.subst (σ : Substitution Γ Δ) : LayoutWidth Γ → LayoutWidth Δ
  | .cells n => .cells n
  | .sizeOf ty => .sizeOf (ty.subst σ)
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)

/-- The optional width is an extra offset in a resource path. Executable
code continues to use the existing CPS syntax and literal offsets. -/
structure LayoutPath (Γ : List VarSort) where
  base : Path Γ
  offset : Option (LayoutWidth Γ)

noncomputable def LayoutPath.interp (env : Env GF Γ) (path : LayoutPath Γ) : Expr :=
  match path.offset with
  | none => path.base.interp env
  | some width => .binOp .offset (path.base.interp env) (.lit (.int (width.interp env : Int)))

def LayoutPath.subst (σ : Substitution Γ Δ) (path : LayoutPath Γ) : LayoutPath Δ :=
  ⟨path.base.subst σ, path.offset.map (LayoutWidth.subst σ)⟩

inductive LayoutContents (Γ : List VarSort) where
  | typed : Ty Γ → LayoutContents Γ
  | uninit : LayoutWidth Γ → LayoutContents Γ

noncomputable def LayoutContents.interp (env : Env GF Γ) : LayoutContents Γ → Nat × Ownership GF
  | .typed ty => let t := (ty.interp env).ty; (t.size, t.own)
  | .uninit width => let n := width.interp env; (n, uninitOwnership n)

def LayoutContents.subst (σ : Substitution Γ Δ) : LayoutContents Γ → LayoutContents Δ
  | .typed ty => .typed (ty.subst σ)
  | .uninit width => .uninit (width.subst σ)

/-- An owned slice carries its allocation denominator independently of its
own width. A plain entry keeps its original sorted interpretation. -/
inductive LayoutResource (Γ : List VarSort) where
  | plain : Resource Γ → LayoutResource Γ
  | owned : LayoutPath Γ → LayoutWidth Γ → LayoutContents Γ → LayoutResource Γ

noncomputable def LayoutResource.interp (env : Env GF Γ) : LayoutResource Γ → TypeCtxEntry GF
  | .plain entry => entry.interp env
  | .owned path allocation contents =>
    let (width, own) := contents.interp env
    .hasty (path.interp env) (ownPtrOwnership (allocation.interp env) width own)

def LayoutResource.subst (σ : Substitution Γ Δ) : LayoutResource Γ → LayoutResource Δ
  | .plain entry => .plain (entry.subst σ)
  | .owned path allocation contents => .owned (path.subst σ) (allocation.subst σ) (contents.subst σ)

abbrev LayoutResources (Γ : List VarSort) := List (LayoutResource Γ)

noncomputable def LayoutResources.interp (env : Env GF Γ) (entries : LayoutResources Γ) : TypeCtx GF :=
  entries.map (LayoutResource.interp env)

def LayoutResources.subst (σ : Substitution Γ Δ) (entries : LayoutResources Γ) : LayoutResources Δ :=
  entries.map (LayoutResource.subst σ)

/-- The actual argument vector binds values in the layout demand. Size
expressions in that demand still see the ambient type and lifetime slots. -/
structure LayoutContinuation (Γ : List VarSort) where
  target : Val Γ
  entry : LocalLifetimes Γ
  arity : Nat
  demand : LayoutResources (vals Γ arity)

noncomputable def LayoutContinuation.interp (entry : LayoutContinuation Γ) (env : Env GF Γ) : ContCtxEntry GF :=
  ⟨env.resolveVal entry.target, entry.entry.interp env, entry.arity,
    fun args => entry.demand.interp (env.extendVals args)⟩

def LayoutContinuation.subst (entry : LayoutContinuation Γ) (σ : Substitution Γ Δ) : LayoutContinuation Δ :=
  ⟨entry.target.replace σ, entry.entry.replace σ, entry.arity, entry.demand.subst (σ.liftVals entry.arity)⟩

abbrev LayoutContinuations (Γ : List VarSort) := List (LayoutContinuation Γ)

noncomputable def LayoutContinuations.interp (entries : LayoutContinuations Γ) (env : Env GF Γ) : ContCtx GF :=
  entries.map (·.interp env)

structure LayoutBodyJudgment (Γ : List VarSort) where
  external : Edges Γ
  localLifetimes : LocalLifetimes Γ
  continuations : LayoutContinuations Γ
  input : LayoutResources Γ
  code : Code Γ

noncomputable def LayoutBodyJudgment.at (body : LayoutBodyJudgment Γ) (env : Env GF Γ) : IProp GF :=
  typedBody (body.external.interp env) (body.localLifetimes.interp env)
    (body.continuations.interp env) (body.input.interp env) (body.code.interp env)

def LayoutBodyJudgment.Valid (body : LayoutBodyJudgment Γ) (GF : BundledGFunctors) [TypeG GF] : Prop :=
  ∀ env : Env GF Γ, ⊢ body.at env

def LayoutBodyJudgment.subst (body : LayoutBodyJudgment Γ) (σ : Substitution Γ Δ) : LayoutBodyJudgment Δ :=
  ⟨body.external.replace σ, body.localLifetimes.replace σ, body.continuations.map (·.subst σ),
    body.input.subst σ, body.code.subst σ⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
