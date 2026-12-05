module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Example.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample

variable {GF : BundledGFunctors} [TypeG GF]

/-! A proof-track package for the combined source shape. The source field is
the inductive `Body` derivation for `ordinaryCallBody`, whose syntax is
F-let, boxed F-call, lifetime end, result delete and frame delete. The
remaining fields are the independently indexed #7416 layout extraction,
result transfer and exact delete-width obligation. The semantic post-delete
theorem is derived from these fields. The final open-layout-to-`Body`
correspondence remains an explicit follow-up because the two syntax indices
have different scopes. -/
structure CombinedCallDelete where

  source : MainDerivation "return" ordinaryCallBody
  extraction : LayoutExtract external locals (site.inputs signature) input frame
  transfer : OpenSort.LayoutIncl (external.replace Substitution.weakenVal)
    (locals.replace Substitution.weakenVal)
    (site.result signature :: frame.subst Substitution.weakenVal) contract.demand
  deleteWidths : ∀ env : Env GF ReturnScope,
    DeleteWidths env (.sizeOf returnType) (.sizeOf returnType) (.typed returnType)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
