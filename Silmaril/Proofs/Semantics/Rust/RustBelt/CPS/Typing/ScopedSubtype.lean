module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Subtype.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.ScopedType.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Monotone.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Equalization.Transport.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType

open Silmaril.Semantics.Rust.RustBelt
open CPS.Typing CPS.Typing.ScopedType CPS.Typing.OwnedDerivation
open Iris Iris.BI Iris.Std Lifetime Packed
open RecursiveBody (Polarity)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem external_prefix (E F : ExternalCtx) :
    externalCtx (GF := GF) (E ++ F) ⊢ externalCtx E := by
  induction E with
  | nil =>
    change _ ⊢ ⌜True⌝
    iintro _
    ipureintro
    trivial
  | cons edge E ih =>
    simp only [List.cons_append, externalCtx]
    iintro ⟨Hedge, Hrest⟩
    iframe Hedge
    iapply ih $$ Hrest

private theorem subtype_append {E : ExternalCtx} {L : LocalCtx} {x y : PackedType GF}
    (self : subtype E L x y) (extra : ExternalCtx) : subtype (E ++ extra) L x y := by
  intro q
  iintro HL
  ihave #Hsub := self q $$ HL
  iintro !> Hctx
  iapply Hsub
  iapply external_prefix E extra $$ Hctx

private def TypeSound (L : LocalCtx) (metadata : TypeRequirements) {scope : Nat}
    (env : Vector Lft scope) (required : ExternalCtx) (p : Polarity) (a b : ScopedType scope)
    (x y : PackedType GF) : Prop :=
  ∀ E, required ⊆ E → subtype E L x y →
    subtype E L (a.interp env metadata (p.left x y)) (b.interp env metadata (p.right x y))

private def ArgsSound (L : LocalCtx) (metadata : TypeRequirements) {scope arity : Nat}
    (env : Vector Lft scope) (required : ExternalCtx) (p : Polarity) (a b : ScopedArguments scope arity)
    (x y : PackedType GF) : Prop :=
  ∀ E, required ⊆ E → subtype E L x y → List.Forall₂ (subtype E L)
    (a.interp env metadata (p.left x y)).toList (b.interp env metadata (p.right x y)).toList

theorem subtype_interp {L : LocalCtx} {metadata : TypeRequirements} {scope : Nat}
    {env : Vector Lft scope} {required : ExternalCtx} {p : Polarity} {a b : ScopedType scope}
    (sub : ScopedType.Subtype L metadata env required p a b) (E : ExternalCtx)
    (available : required ⊆ E) {x y : PackedType GF} (self : subtype E L x y) :
    subtype E L (a.interp env metadata (p.left x y)) (b.interp env metadata (p.right x y)) := by
  suffices sound : TypeSound L metadata env required p a b x y from sound E available self
  refine ScopedType.Subtype.rec
    (motive_1 := fun env required p a b _ => TypeSound L metadata env required p a b x y)
    (motive_2 := fun env required p a b _ => ArgsSound L metadata env required p a b x y)
    ?_ ?_ ?_ ?_ sub
  · intro _ env required p a b sub E available self
    exact RecursiveBody.subtype_interp E L available sub self
  · intro scope binders arity env required p args₁ args₂ result₁ result₂ edges₁ edges₂
      constraints _ _ argSound resultSound E available self
    rw [ScopedType.interp, ScopedType.interp]
    apply fn_subtype_map E L _ _ id
    intro selected call
    let extended := env ++ selected
    let external := scopedFunctionExternal extended metadata args₂ result₂ edges₂ call
    let EE := E ++ external
    have includes : required ++ external ⊆ EE := by
      intro edge mem
      rcases List.mem_append.mp mem with inherited | declared
      · exact List.mem_append_left _ (available inherited)
      · exact List.mem_append_right _ declared
    have related := subtype_append self external
    refine ⟨external_sat_of_inclusions EE L _
      (fun edge mem => lifetime_inclusion_interp EE includes (constraints selected call edge mem)), ?_,
      resultSound selected call EE includes related⟩
    simpa only [Polarity.right_flip, Polarity.left_flip, id_eq] using argSound selected call EE includes related
  · intro _ _ _ _
    exact fun _ _ _ => .nil
  · intro _ _ _ _ _ _ _ _ _ _ _ earlier last E available self
    simp only [ScopedArguments.interp, Vector.toList_push]
    exact (earlier E available self).append (.cons (last E available self) .nil)

theorem fixed_function_subtype (E : ExternalCtx) (L : LocalCtx) {required : ExternalCtx}
    (available : required ⊆ E) {scope binders arity : Nat} {env : Vector Lft scope}
    {args₁ args₂ : ScopedArguments (scope + binders) arity} {result₁ result₂ : ScopedType (scope + binders)}
    {edges₁ edges₂ : List (LifetimeRef (scope + binders) × LifetimeRef (scope + binders))}
    (sub : ScopedType.Subtype L ⟨[], []⟩ env required .positive
      (.function binders args₁ result₁ edges₁) (.function binders args₂ result₂ edges₂)) :
    subtype E L (fixedFunction (GF := GF) env binders args₁ result₁ edges₁)
      (fixedFunction env binders args₂ result₂ edges₂) :=
  fixpoint_mono E L _ _ (function_contractive binders args₁ result₁ edges₁ env ⟨[], []⟩)
    (function_contractive binders args₂ result₂ edges₂ env ⟨[], []⟩)
    (fun _ _ self => subtype_interp sub E available self)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ScopedType
