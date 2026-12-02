module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Lifetime
open OwnedDerivation (LifetimeRef)

/-- Replace each source index by a target index or a fixed lifetime. -/
abbrev LifetimeSubstitution (source target : Nat) := Fin source → LifetimeRef target

def LifetimeSubstitution.apply {source target : Nat} (σ : LifetimeSubstitution source target) :
    LifetimeRef source → LifetimeRef target
  | .fixed κ => .fixed κ
  | .bound i => σ i

def LifetimeSubstitution.rename {source target : Nat} (rename : Fin source → Fin target) :
    LifetimeSubstitution source target :=
  fun i => .bound (rename i)

def LifetimeSubstitution.weaken {scope : Nat} (binders : Nat) : LifetimeRef scope → LifetimeRef (scope + binders)
  | .fixed κ => .fixed κ
  | .bound i => .bound (i.castAdd binders)

/-- The ambient indices are substituted and weakened. Appended bound
indices still refer to the corresponding newly bound lifetime. -/
def LifetimeSubstitution.lift {source target : Nat}
    (σ : LifetimeSubstitution source target) (binders : Nat) :
    LifetimeSubstitution (source + binders) (target + binders) :=
  fun i => if ambient : i.val < source then LifetimeSubstitution.weaken binders (σ ⟨i.val, ambient⟩)
    else .bound ⟨target + (i.val - source), by have := i.isLt; omega⟩

def LifetimeSubstitution.environment {source target : Nat}
    (σ : LifetimeSubstitution source target) (env : Vector Lft target) : Vector Lft source :=
  Vector.ofFn (fun i => LifetimeRef.resolve env (σ i))

def LifetimeSubstitution.edges {source target : Nat} (σ : LifetimeSubstitution source target)
    (edges : List (LifetimeRef source × LifetimeRef source)) : List (LifetimeRef target × LifetimeRef target) :=
  edges.map (fun (a, b) => (σ.apply a, σ.apply b))

mutual
  def ScopedType.subst {source target : Nat} (σ : LifetimeSubstitution source target) :
      ScopedType source → ScopedType target
    | .data body => .data (body.mapLifetime σ.apply)
    | .function binders args result declared =>
      let lifted := σ.lift binders
      .function binders (args.subst lifted) (result.subst lifted) (lifted.edges declared)

  def ScopedArguments.subst {source target arity : Nat} (σ : LifetimeSubstitution source target) :
      ScopedArguments source arity → ScopedArguments target arity
    | .nil => .nil
    | .push args ty => .push (args.subst σ) (ty.subst σ)
end

/-- All input positions contain the open recursive type. -/
def ScopedArguments.selfInputs (scope : Nat) : (arity : Nat) → ScopedArguments scope arity
  | 0 => .nil
  | n + 1 => .push (selfInputs scope n) (.data .self)

/-- A recursive callable head with boxed self inputs and result. The
declared edges may relate its selected lifetimes to enclosing lifetimes. -/
structure RecursiveCallable (arity : Nat) where
  scope : Nat
  ambient : Vector Lft scope
  binders : Nat
  declared : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))

def RecursiveCallable.inputs {n : Nat} (signature : RecursiveCallable n) :
    ScopedArguments (signature.scope + signature.binders) n :=
  ScopedArguments.selfInputs _ n

def RecursiveCallable.closeAmbient {n : Nat} (signature : RecursiveCallable n) :
    LifetimeSubstitution signature.scope 0 :=
  fun i => .fixed (signature.ambient.get i)

/-- Create the selected external clause list by closing the ambient
scope under the call's own lifetime binder. -/
def RecursiveCallable.declaredAt {n : Nat} (signature : RecursiveCallable n)
    (selected : Vector Lft signature.binders) : ExternalCtx :=
  let resolve := LifetimeRef.resolve ((#v[] : Vector Lft 0) ++ selected)
  ((signature.closeAmbient.lift signature.binders).edges signature.declared).map
    (fun (short, long) => (resolve short, resolve long))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
