module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.OwnerConversion.Example.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload

open Iris
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def concreteShort : Lifetime.Lft := ({Pos.xH} : Lifetime.Lft)

noncomputable def concreteLong : Lifetime.Lft := ({Pos.xO Pos.xH} : Lifetime.Lft)

def concreteValue : Value := .lit (.loc ⟨0, 0⟩)

/-- A closed witness for the frozen open scope. The ambient type is the
integer signature, while the two lifetime slots retain distinct values. -/
noncomputable def concreteEnv : Env GF Scope :=
  let e0 : Env GF [] := Env.empty
  let e1 := e0.extend (s := .lft) concreteLong
  let e2 := e1.extend (s := .lft) concreteShort
  let e3 := e2.extend (s := .val) concreteValue
  let e4 := e3.extend (s := .val) concreteValue
  let e5 := e4.extend (s := .val) concreteValue
  let e6 := e5.extend (s := .val) concreteValue
  e6.extend (s := .type) (TypeMeaning.withoutRequirements (GF := GF) intPacked)

/-- An explicit relation between an open payload environment and the concrete
owned interpretation used for extraction. The ambient type is retained as a
CoreType witness, and both source and target lifetime terms are retained as
concrete lifetime indices. -/
structure EnvRelation (env : Env GF Scope) (ambient : SignatureType Lifetime.Lft)
    (short' long' : Lifetime.Lft) : Prop where
  ambient : (env.lookup (Var.here (s := .type))).ty = ambient.toCore.interp
  short : env.resolveLft short = short'
  long : env.resolveLft long = long'

def sourceCore (ambient : SignatureType Lifetime.Lft) (long' : Lifetime.Lft) : CoreType :=
  .product [ambient.toCore, .shared long' (.layout .integer)]

def targetCore (ambient : SignatureType Lifetime.Lft) (short' : Lifetime.Lft) : CoreType :=
  .product [ambient.toCore, .shared short' (.layout .integer)]

def payloadSignature (ambient : SignatureType Lifetime.Lft) (short' long' : Lifetime.Lft) : FunctionSignature 1 :=
  ⟨#v[.core (.product [ambient, .shared long' (.layout .integer)])],
    .core (.product [ambient, .shared short' (.layout .integer)]), []⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.Payload
