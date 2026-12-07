module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CombinedCallDelete.Payload
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortCall

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload

open Iris
open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample
open Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

variable {GF : BundledGFunctors} [TypeG GF]

theorem source_interp (env : Env GF Scope) (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : EnvRelation env ambient short' long') :
    (sourceType.interp env).ty = (sourceCore ambient long').interp := by
  change Packed.packedProduct
      [(env.lookup (Var.here (s := .type))).ty,
       Packed.sharedRef (env.resolveLft long) intPacked] = _
  rw [rel.ambient, rel.long]
  rfl

theorem target_interp (env : Env GF Scope) (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (rel : EnvRelation env ambient short' long') :
    (targetType.interp env).ty = (targetCore ambient short').interp := by
  change Packed.packedProduct
      [(env.lookup (Var.here (s := .type))).ty,
       Packed.sharedRef (env.resolveLft short) intPacked] = _
  rw [rel.ambient, rel.short]
  rfl

theorem source_target_width (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    (sourceCore ambient long').width = (targetCore ambient short').width := by
  cases ambient <;> rfl

theorem source_target_contents_width (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    (Contents.ofCore (sourceCore ambient long')).width =
      (Contents.ofCore (targetCore ambient short')).width := by
  rw [core_contents_width, core_contents_width, source_target_width]

theorem source_target_shared_indices (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    sourceCore ambient long' = .product [ambient.toCore, .shared long' (.layout .integer)] ∧
      targetCore ambient short' = .product [ambient.toCore, .shared short' (.layout .integer)] :=
  ⟨rfl, rfl⟩

theorem source_target_core_subtype (L : LocalCtx) (E : ExternalCtx)
    (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft)
    (incl : LifetimeInclusion L E short' long') :
    CoreSubtype L E (sourceCore ambient long') (targetCore ambient short') := by
  apply CoreSubtype.product
  exact .cons (.refl ambient.toCore) (.cons (.shared incl (.refl _)) .nil)

theorem payload_owned_extract (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) :
    ExtractInputs
      [(.var "moveBox", .function (.fixed (payloadSignature ambient short' long'))),
       (.var "frame", .whole (.uninit 2)),
       (.var "arg", .whole (Contents.ofCore (sourceCore ambient long')))]
      [(.var "arg", .whole (Contents.ofCore (sourceCore ambient long')))]
      [(.var "moveBox", .function (.fixed (payloadSignature ambient short' long'))),
       (.var "frame", .whole (.uninit 2))] := by
  exact ExtractInputs.cons (.perm ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))) .nil

theorem payload_result_delete
    {L : LocalCtx} {E : ExternalCtx} {rest : OwnedDerivation.Context} {next : Expr}
    {ambient : SignatureType Lifetime.Lft} {short' : Lifetime.Lft}
    (bound : "result" ∈ ("result" :: "moveBox" :: "frame" :: "arg" :: "return" :: []))
    (tail : Body "return" L ["result", "moveBox", "frame", "arg", "return"] rest next [] L
      (.core (.product [ambient, .shared short' (.layout .integer)])) E)
    (take : Extract (.var "result") (.whole (Contents.ofCore (targetCore ambient short')))
      [(.var "result", .whole (Contents.ofCore (targetCore ambient short')))] rest) :
    Body "return" L ["result", "moveBox", "frame", "arg", "return"]
      [(.var "result", .whole (Contents.ofCore (targetCore ambient short')))]
      (.letIn .anon
        (deleteExpr ((Contents.ofCore (targetCore ambient short')).width : Int) (.var "result")) next)
      [] L (.core (.product [ambient, .shared short' (.layout .integer)])) E := by
  exact Body.delete bound take tail

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload
