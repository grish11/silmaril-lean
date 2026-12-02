module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Substitution.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI Lifetime

variable {Γ Δ : List VarSort} {n m : Nat}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Continuation argument slots follow the order of the value vector. -/
def vals (Γ : List VarSort) : Nat → List VarSort
  | 0 => Γ
  | n + 1 => .val :: vals Γ n

def Env.extendVals (env : Env GF Γ) : {n : Nat} → Vector Value n → Env GF (vals Γ n)
  | 0, _ => env
  | _ + 1, args => (env.extendVals args.tail).extend (s := .val) args.head

def Env.resolveVal (env : Env GF Γ) (a : Val Γ) : Value := a.interp env.lookup

def Substitution.liftVals (σ : Substitution Γ Δ) : (n : Nat) → Substitution (vals Γ n) (vals Δ n)
  | 0 => σ
  | n + 1 => Substitution.lift (σ.liftVals n) .val

abbrev Resources (Γ : List VarSort) := List (Resource Γ)

noncomputable def Resources.interp (env : Env GF Γ) (entries : Resources Γ) : TypeCtx GF :=
  entries.map (Resource.interp env)

def Resources.subst (σ : Substitution Γ Δ) (entries : Resources Γ) : Resources Δ :=
  entries.map (Resource.subst σ)

/-- A fixed-shape source demand whose paths may refer to the actual supplied
arguments. The entry lifetimes and the target are in the outer context. -/
structure Continuation (Γ : List VarSort) where
  target : Val Γ
  entry : LocalLifetimes Γ
  arity : Nat
  demand : Resources (vals Γ arity)

abbrev Continuations (Γ : List VarSort) := List (Continuation Γ)

noncomputable def Continuation.interp (entry : Continuation Γ) (env : Env GF Γ) : ContCtxEntry GF :=
  ⟨env.resolveVal entry.target, entry.entry.interp env, entry.arity,
    fun args => entry.demand.interp (env.extendVals args)⟩

def Continuation.subst (entry : Continuation Γ) (σ : Substitution Γ Δ) : Continuation Δ :=
  ⟨entry.target.replace σ, entry.entry.replace σ, entry.arity, entry.demand.subst (σ.liftVals entry.arity)⟩

noncomputable def Continuations.interp (entries : Continuations Γ) (env : Env GF Γ) : ContCtx GF :=
  entries.map (·.interp env)

def Continuations.subst (entries : Continuations Γ) (σ : Substitution Γ Δ) : Continuations Δ :=
  entries.map (·.subst σ)

/-- Named CPS templates close over their sorted capture table. Raw jumps
and calls use an ordered vector of sorted paths. -/
inductive Code (Γ : List VarSort) where
  | template (expr : Expr) (captures : List (String × Val Γ))
      (closed : expr.Closed (captures.map Prod.fst))
  | jump {n : Nat} (target : Val Γ) (args : Vector (Path Γ) n)
  | call {n : Nat} (callee : Path Γ) (args : Vector (Path Γ) n) (ret : Val Γ)

def closeCaptures (env : Env GF Γ) (captures : List (String × Val Γ)) (expr : Expr) : Expr :=
  captures.foldr (fun (name, a) body => body.subst name (env.resolveVal a).toExpr) expr

def Code.interp (code : Code Γ) (env : Env GF Γ) : Expr :=
  match code with
  | .template expr captures _ => closeCaptures env captures expr
  | .jump target args => .app (env.resolveVal target).toExpr (args.toList.map (Path.interp env))
  | .call callee args ret => callPaths (callee.interp env) (args.toList.map (Path.interp env))
      (env.resolveVal ret)

def Code.subst (code : Code Γ) (σ : Substitution Γ Δ) : Code Δ :=
  match code with
  | .template expr captures closed =>
    .template expr (captures.map (fun (name, a) => (name, a.replace σ))) (by
      simpa only [List.map_map, Function.comp_def] using closed)
  | .jump target args => .jump (target.replace σ) (args.map (Path.subst σ))
  | .call callee args ret => .call (callee.subst σ) (args.map (Path.subst σ)) (ret.replace σ)

structure BodyJudgment (Γ : List VarSort) where
  external : Edges Γ
  localLifetimes : LocalLifetimes Γ
  continuations : Continuations Γ
  input : Resources Γ
  code : Code Γ

noncomputable def BodyJudgment.at (j : BodyJudgment Γ) (env : Env GF Γ) : IProp GF :=
  typedBody (j.external.interp env) (j.localLifetimes.interp env)
    (j.continuations.interp env) (j.input.interp env) (j.code.interp env)

/-- As in paper §7, the sort valuation is outside the entailment and
the thread and spatial hypotheses are inside it. -/
def BodyJudgment.Valid (j : BodyJudgment Γ) (GF : BundledGFunctors) [TypeG GF] : Prop :=
  ∀ env : Env GF Γ, ⊢ j.at env

def BodyJudgment.subst (j : BodyJudgment Γ) (σ : Substitution Γ Δ) : BodyJudgment Δ :=
  ⟨j.external.replace σ, j.localLifetimes.replace σ, j.continuations.subst σ,
    j.input.subst σ, j.code.subst σ⟩

structure InstructionJudgment (Γ : List VarSort) where
  external : Edges Γ
  localLifetimes : LocalLifetimes Γ
  input : Resources Γ
  code : Code Γ
  output : Resources (.val :: Γ)

noncomputable def InstructionJudgment.at (j : InstructionJudgment Γ) (env : Env GF Γ) : IProp GF :=
  typedInstruction (j.external.interp env) (j.localLifetimes.interp env)
    (j.input.interp env) (j.code.interp env)
    (fun result => j.output.interp (env.extend (s := .val) result))

def InstructionJudgment.Valid (j : InstructionJudgment Γ) (GF : BundledGFunctors) [TypeG GF] : Prop :=
  ∀ env : Env GF Γ, ⊢ j.at env

def InstructionJudgment.subst (j : InstructionJudgment Γ) (σ : Substitution Γ Δ) : InstructionJudgment Δ :=
  ⟨j.external.replace σ, j.localLifetimes.replace σ, j.input.subst σ, j.code.subst σ,
    j.output.subst (σ.lift .val)⟩

/-- The bound environment of the body in frozen function ownership.
The fresh-call slot precedes the selected lifetimes. The return target is
introduced before the ordered argument vector. -/
abbrev CallScope (Γ : List VarSort) (lifetimes arity : Nat) :=
  vals (.val :: .lft :: lfts Γ lifetimes) arity

def Env.enterCall (env : Env GF Γ) (selected : Vector Lft m) (call : Lft)
    (ret : Value) (args : Vector Value n) : Env GF (CallScope Γ m n) :=
  (((env.extendLfts selected).extend (s := .lft) call).extend (s := .val) ret).extendVals args

def Substitution.liftCall (σ : Substitution Γ Δ) (lifetimes arity : Nat) :
    Substitution (CallScope Γ lifetimes arity) (CallScope Δ lifetimes arity) :=
  Substitution.liftVals (Substitution.lift (Substitution.lift (σ.liftLfts lifetimes) .lft) .val) arity

noncomputable def BodyJudgment.callAt (j : BodyJudgment (CallScope Γ m n)) (env : Env GF Γ)
    (selected : Vector Lft m) (call : Lft) (ret : Value) (args : Vector Value n) : IProp GF :=
  j.at (env.enterCall selected call ret args)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
