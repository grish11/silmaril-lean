module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Primitive.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed

/-- The body of a single source `μ` binder. The only free type variable
is `self`. Products and sums do not guard it. -/
inductive RecursiveBody where
  | self
  | unit
  | integer
  | boolean
  | owned (allocation : Nat) (pointee : RecursiveBody)
  | unique (lifetime : Lft) (pointee : RecursiveBody)
  | shared (lifetime : Lft) (pointee : RecursiveBody)
  | product (fields : List RecursiveBody)
  | sum (variants : List RecursiveBody)

namespace RecursiveBody

mutual
  /-- Source guardedness. Every occurrence of the bound variable is
  below an owning pointer or a reference. -/
  inductive Guarded : RecursiveBody → Prop where
    | unit : Guarded .unit
    | integer : Guarded .integer
    | boolean : Guarded .boolean
    | owned (n : Nat) (body : RecursiveBody) : Guarded (.owned n body)
    | unique (κ : Lft) (body : RecursiveBody) : Guarded (.unique κ body)
    | shared (κ : Lft) (body : RecursiveBody) : Guarded (.shared κ body)
    | product {fields} : GuardedList fields → Guarded (.product fields)
    | sum {variants} : GuardedList variants → Guarded (.sum variants)

  inductive GuardedList : List RecursiveBody → Prop where
    | nil : GuardedList []
    | cons {ty types} : Guarded ty → GuardedList types → GuardedList (ty :: types)
end

theorem Guarded.self_rejected : ¬ Guarded .self := fun guard => nomatch guard

mutual
  def width (selfWidth : Nat) : RecursiveBody → Nat
    | .self => selfWidth
    | .unit => 0
    | .integer | .boolean | .owned .. | .unique .. | .shared .. => 1
    | .product fields => (widths selfWidth fields).sum
    | .sum variants => 1 + (widths selfWidth variants).foldr max 0

  def widths (selfWidth : Nat) : List RecursiveBody → List Nat
    | [] => []
    | ty :: types => width selfWidth ty :: widths selfWidth types
end

/-- The lifetime metadata computed by the source's type constructor instances. -/
structure Requirements where
  lifetimes : List Lft
  external : ExternalCtx

mutual
  def requirements (self : Requirements) : RecursiveBody → Requirements
    | .self => self
    | .unit | .integer | .boolean => ⟨[], []⟩
    | .owned _ ty => requirements self ty
    | .unique κ ty | .shared κ ty =>
      let inside := requirements self ty
      ⟨[κ], inside.external ++ inside.lifetimes.map (fun α => (κ, α))⟩
    | .product types | .sum types => requirementsList self types

  def requirementsList (self : Requirements) : List RecursiveBody → Requirements
    | [] => ⟨[], []⟩
    | ty :: types =>
      let first := requirements self ty
      let rest := requirementsList self types
      ⟨first.lifetimes ++ rest.lifetimes, first.external ++ rest.external⟩
end

/-- Frozen two-pass metadata calculation for a recursive type. -/
def fixedRequirements (body : RecursiveBody) : Requirements :=
  let lifetimes := (body.requirements ⟨[], []⟩).lifetimes
  ⟨lifetimes, (body.requirements ⟨lifetimes, []⟩).external⟩

variable {GF : BundledGFunctors} [TypeG GF]

mutual
  noncomputable def interp (self : PackedType GF) : RecursiveBody → PackedType GF
    | .self => self
    | .unit => packedUnit
    | .integer => intPacked
    | .boolean => boolPacked
    | .owned n ty => Shared.OwnedPointer.packedOwnPtr n (interp self ty)
    | .unique κ ty => Shared.UniqueRef.packedUniqueRef κ (interp self ty)
    | .shared κ ty => sharedRef κ (interp self ty)
    | .product fields => packedProduct (interpList self fields)
    | .sum variants => packedSum (interpList self variants)

  noncomputable def interpList (self : PackedType GF) : List RecursiveBody → List (PackedType GF)
    | [] => []
    | ty :: types => interp self ty :: interpList self types
end

def interpWf (body : RecursiveBody) (self : PackedType GF) (wf : TyWf self) : TyWf (body.interp self) :=
  let required := body.requirements ⟨wf.lfts, wf.wfE⟩
  ⟨required.lifetimes, required.external⟩

end RecursiveBody

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
