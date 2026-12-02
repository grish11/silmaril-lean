module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Subtype.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType

open Iris Lifetime OwnedDerivation
open RecursiveBody (Polarity)

mutual
  /-- Open structural inclusion at a common lifetime environment and
  recursive metadata. Entering a callable extends the shared environment
  by its bound vector, keeping arity and binder order. -/
  inductive Subtype (L : LocalCtx) (metadata : TypeRequirements) :
      {scope : Nat} → Vector Lft scope → ExternalCtx → Polarity → ScopedType scope → ScopedType scope → Prop where
    | data {scope : Nat} {env : Vector Lft scope} {E p} {a b : RecursiveBody (LifetimeRef scope)} :
        RecursiveBody.Subtype L E p (a.mapLifetime (LifetimeRef.resolve env))
          (b.mapLifetime (LifetimeRef.resolve env)) → Subtype L metadata env E p (.data a) (.data b)
    | function {scope binders arity : Nat} {env : Vector Lft scope} {E p}
        {args₁ args₂ : ScopedArguments (scope + binders) arity} {result₁ result₂ : ScopedType (scope + binders)}
        {edges₁ edges₂ : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))} :
        (∀ (selected : Vector Lft binders) (call : Lft),
          let extended := env ++ selected
          let EE := E ++ scopedFunctionExternal extended metadata args₂ result₂ edges₂ call
          CallOutlives L EE (scopedFunctionExternal extended metadata args₁ result₁ edges₁ call)) →
        (∀ (selected : Vector Lft binders) (call : Lft),
          let extended := env ++ selected
          let EE := E ++ scopedFunctionExternal extended metadata args₂ result₂ edges₂ call
          ArgumentsSubtype L metadata extended EE p.flip args₂ args₁) →
        (∀ (selected : Vector Lft binders) (call : Lft),
          let extended := env ++ selected
          let EE := E ++ scopedFunctionExternal extended metadata args₂ result₂ edges₂ call
          Subtype L metadata extended EE p result₁ result₂) →
        Subtype L metadata env E p (.function binders args₁ result₁ edges₁) (.function binders args₂ result₂ edges₂)

  /-- Pointwise inclusion of ordered, equally sized argument vectors. -/
  inductive ArgumentsSubtype (L : LocalCtx) (metadata : TypeRequirements) :
      {scope : Nat} → {arity : Nat} → Vector Lft scope → ExternalCtx → Polarity →
      ScopedArguments scope arity → ScopedArguments scope arity → Prop where
    | nil {scope : Nat} {env : Vector Lft scope} {E p} :
        ArgumentsSubtype L metadata env E p .nil .nil
    | push {scope arity : Nat} {env : Vector Lft scope} {E p} {a b : ScopedType scope}
        {args₁ args₂ : ScopedArguments scope arity} :
        ArgumentsSubtype L metadata env E p args₁ args₂ → Subtype L metadata env E p a b →
        ArgumentsSubtype L metadata env E p (.push args₁ a) (.push args₂ b)
end

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.ScopedType
