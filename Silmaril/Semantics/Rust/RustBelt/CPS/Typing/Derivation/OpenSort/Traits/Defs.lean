module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Packed

/-- Frozen Copy applies to ownership persistence and shared access.
Send transports ownership, and Sync transports sharing. -/
inductive Trait where
  | copy | send | sync

def Trait.holds {GF : BundledGFunctors} [TypeG GF] (trait : Trait) (ty : PackedType GF) : Prop :=
  match trait with
  | .copy => PackedCopy ty
  | .send => Send ty
  | .sync => Sync ty

variable {Γ : List VarSort}

/-- Explicit trait hypotheses on sorted type variables. -/
abbrev TraitContext (Γ : List VarSort) := List (Trait × Var Γ .type)

/-- Interpret only the trait assumptions declared for a type variable. -/
def TraitContext.Satisfied {GF : BundledGFunctors} [TypeG GF]
    (assumptions : TraitContext Γ) (env : Env GF Γ) : Prop :=
  ∀ trait i, (trait, i) ∈ assumptions → trait.holds (env.lookup i).ty

mutual
  /-- Structural trait evidence for the supported open types. Shared
  reference Copy has no pointee premise. Both Send and Sync of a shared
  reference consume pointee Sync. -/
  inductive HasTrait (assumptions : TraitContext Γ) : Trait → Ty Γ → Prop where
    | var {trait : Trait} {i : Var Γ .type} :
        (trait, i) ∈ assumptions → HasTrait assumptions trait (.var i)
    | boolean {trait} : HasTrait assumptions trait .boolean
    | integer {trait} : HasTrait assumptions trait .integer
    | uninit {trait} (width : Nat) : HasTrait assumptions trait (.uninit width)
    | function {trait} {m n : Nat} (args : Types (lfts Γ m) n) (result : Ty (lfts Γ m))
        (declared : Edges (.lft :: lfts Γ m)) :
        HasTrait assumptions trait (.function m args result declared)
    | ownedSend {allocation : Nat} {ty : Ty Γ} :
        HasTrait assumptions .send ty → HasTrait assumptions .send (.owned allocation ty)
    | ownedSync {allocation : Nat} {ty : Ty Γ} :
        HasTrait assumptions .sync ty → HasTrait assumptions .sync (.owned allocation ty)
    | boxSend {ty : Ty Γ} : HasTrait assumptions .send ty → HasTrait assumptions .send (.box ty)
    | boxSync {ty : Ty Γ} : HasTrait assumptions .sync ty → HasTrait assumptions .sync (.box ty)
    | uniqueSend {κ : LftTerm Γ} {ty : Ty Γ} :
        HasTrait assumptions .send ty → HasTrait assumptions .send (.unique κ ty)
    | uniqueSync {κ : LftTerm Γ} {ty : Ty Γ} :
        HasTrait assumptions .sync ty → HasTrait assumptions .sync (.unique κ ty)
    | sharedCopy (κ : LftTerm Γ) (ty : Ty Γ) : HasTrait assumptions .copy (.shared κ ty)
    | sharedSend {κ : LftTerm Γ} {ty : Ty Γ} :
        HasTrait assumptions .sync ty → HasTrait assumptions .send (.shared κ ty)
    | sharedSync {κ : LftTerm Γ} {ty : Ty Γ} :
        HasTrait assumptions .sync ty → HasTrait assumptions .sync (.shared κ ty)
    | product {trait} {n : Nat} {fields : Types Γ n} :
        HaveTrait assumptions trait fields → HasTrait assumptions trait (.product fields)
    | sum {trait} {n : Nat} {variants : Types Γ n} :
        HaveTrait assumptions trait variants → HasTrait assumptions trait (.sum variants)

  inductive HaveTrait (assumptions : TraitContext Γ) : Trait → {n : Nat} → Types Γ n → Prop where
    | nil {trait} : HaveTrait assumptions trait .nil
    | cons {trait} {n : Nat} {ty : Ty Γ} {rest : Types Γ n} :
        HasTrait assumptions trait ty → HaveTrait assumptions trait rest → HaveTrait assumptions trait (.cons ty rest)
end

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
