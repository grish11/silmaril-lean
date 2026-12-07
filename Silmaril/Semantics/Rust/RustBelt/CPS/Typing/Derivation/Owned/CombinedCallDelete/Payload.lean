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
