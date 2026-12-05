module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CombinedCallDelete.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Example.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Iris.ProgramLogic
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample

variable {GF : BundledGFunctors} [TypeG GF]
variable {Δ : List OpenSort.VarSort}

/-- The ordinary syntax-indexed call has an inductive continuation tail. Its
soundness is supplied by the existing fundamental interpretation of `Body`. -/
theorem combined_source : MainDerivation "return" ordinaryCallBody :=
  ordinary_call_derived

/-- The #7416 layout extraction and actual-result transfer used by the
boxed-call half of the combined proof. -/
theorem combined_extraction : LayoutExtract external locals (site.inputs signature) input frame :=
  LayoutBoxSubtypeExample.extraction

theorem combined_transfer : OpenSort.LayoutIncl
    (external.replace Substitution.weakenVal) (locals.replace Substitution.weakenVal)
    (site.result signature :: frame.subst Substitution.weakenVal) contract.demand :=
  LayoutBoxSubtypeExample.transfer

/-- The post-return delete instruction checks the full returned allocation
width. Its source substitution is covered by the layout judgment substitution
theorem inherited from the open derivation. -/
theorem combined_delete : returnedDelete.Valid GF :=
  LayoutBoxSubtypeExample.return_delete_valid

theorem combined_delete_subst (σ : OpenSort.Substitution
    LayoutBoxSubtypeExample.ReturnScope Δ) :
    (returnedDelete.subst σ).Valid GF :=
  combined_delete.subst σ

theorem combined_package : CombinedCallDelete (GF := GF) where
  source := ordinary_call_derived
  extraction := LayoutBoxSubtypeExample.extraction
  transfer := LayoutBoxSubtypeExample.transfer
  deleteWidths := fun _ => ⟨rfl, rfl⟩

theorem letCallDelete_constructor_checked {ret returnL returnTy external current localCont n scope T rest fn out next}
    (scheme : FunctionScheme n) (selected : scheme.Parameter) (args : Vector String n)
    (fresh : out ∉ scope) (labelFresh : "_k" ∉ scope) (distinct : out ≠ "_k") (fnBound : fn ∈ scope)
    (bound : ∀ p ∈ args.toList, p ∈ scope)
    (known : (.var fn, .function scheme) ∈ T)
    (live : ∀ κ ∈ current.map Prod.fst, CallLifetime current κ external)
    (borrowsLive : (scheme.instantiate selected).borrowLifetimes ⊆ current.map Prod.fst)
    (declared : CallOutlives current external (scheme.instantiate selected).requiredOutlives)
    (take : ExtractInputs T (argumentContext args (scheme.instantiate selected).slots) rest)
    (cleanup : Body ret returnL (out :: scope)
      ((.var out, .whole (scheme.instantiate selected).result.contents) :: rest)
      (.letIn .anon (deleteExpr ((scheme.instantiate selected).result.contents.width : Int) (.var out)) next)
      localCont current returnTy external) :
    Body ret returnL scope T
      (Typing.letCall (.var fn) (args.toList.map Expr.var) (.named out)
        (.letIn .anon (deleteExpr ((scheme.instantiate selected).result.contents.width : Int) (.var out)) next))
      localCont current returnTy external :=
  Body.letCallDelete scheme selected args fresh labelFresh distinct fnBound bound known live borrowsLive declared take cleanup

/-- The checked client reaches the frozen entry adequacy theorem. -/
theorem combined_sound {reached : Config}
    (reach : Reaches ([entry (mainValue combined_source)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  main_sound combined_source reach

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
