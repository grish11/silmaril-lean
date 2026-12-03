module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Recursive.Subtype.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris

variable {Γ Δ : List VarSort} {m n : Nat}

/-- The part of type well-formedness metadata expressible using lifetime terms. -/
structure CallRequirements (Γ : List VarSort) where
  lifetimes : List (LftTerm Γ)
  external : Edges Γ

def CallRequirements.empty : CallRequirements Γ := ⟨[], []⟩

def CallRequirements.append (first rest : CallRequirements Γ) : CallRequirements Γ :=
  ⟨first.lifetimes ++ rest.lifetimes, first.external ++ rest.external⟩

def CallRequirements.borrowed (κ : LftTerm Γ) (inside : CallRequirements Γ) : CallRequirements Γ :=
  ⟨[κ], inside.external ++ inside.lifetimes.map (κ, ·)⟩

def CallRequirements.subst (σ : Substitution Γ Δ) (requirements : CallRequirements Γ) :
    CallRequirements Δ :=
  ⟨requirements.lifetimes.map (Atom.replace σ), requirements.external.replace σ⟩

def CallRequirements.interp {GF : BundledGFunctors} [TypeG GF]
    (requirements : CallRequirements Γ) (env : Env GF Γ) : RecursiveBody.Requirements :=
  ⟨requirements.lifetimes.map env.resolveLft, requirements.external.interp env⟩

mutual
  /-- Free types have valuation-supplied metadata. Recursive metadata is
  currently handled at the lower-level semantic call interface. -/
  def Ty.callRequirements {Γ : List VarSort} : Ty Γ → Option (CallRequirements Γ)
    | .var _ | .recursiveData .. | .recursiveOpen .. => none
    | .boolean | .integer | .uninit _ | .function .. => some .empty
    | .owned _ ty | .box ty => ty.callRequirements
    | .unique κ ty | .shared κ ty => ty.callRequirements.map (CallRequirements.borrowed κ)
    | .product fields | .sum fields => fields.callRequirements

  def Types.callRequirements {Γ : List VarSort} {n : Nat} :
      Types Γ n → Option (CallRequirements Γ)
    | .nil => some .empty
    | .cons ty rest => do
      let first ← ty.callRequirements
      let rest ← rest.callRequirements
      pure (first.append rest)
end

/-- Ambient edges have been weakened past this new lifetime slot. -/
def freshCallEdges (lent : List (LftTerm Γ)) : Edges (.lft :: Γ) :=
  lent.map (fun κ => (.var .here, κ.replace Substitution.weakenLft))

def CallRequirements.callEdges (requirements : CallRequirements Γ) : Edges (.lft :: Γ) :=
  requirements.external.replace Substitution.weakenLft ++ freshCallEdges requirements.lifetimes

/-- Frozen `FP_wf` in the scope of the callee binders, with a separate
nearest lifetime slot for the actual fresh call lifetime. -/
def CallSignature.binderExternal (sig : CallSignature Γ m n) :
    Option (Edges (.lft :: lfts Γ m)) := do
  let args ← sig.args.callRequirements
  let result ← sig.result.callRequirements
  pure (sig.declared ++ args.callEdges ++ result.callEdges)

/-- Substitute the ordinary selected lifetimes below the fresh binder. -/
def CallSignature.externalSyntax (sig : CallSignature Γ m n)
    (selected : Vector (LftTerm Γ) m) : Option (Edges (.lft :: Γ)) :=
  sig.binderExternal.map (Edges.replace (Substitution.lift (Substitution.selectLfts selected) .lft))

/-- Structural satisfaction of an ordered external context. Each edge
uses a path in the external premises and local parent graph. -/
inductive ExternalSat (E : Edges Γ) (L : LocalLifetimes Γ) : Edges Γ → Prop where
  | nil : ExternalSat E L []
  | cons {short long : LftTerm Γ} {rest : Edges Γ} :
      LifetimeIncl E L short long → ExternalSat E L rest → ExternalSat E L ((short, long) :: rest)

def CallSignature.ExternalCertificate (sig : CallSignature Γ m n)
    (selected : Vector (LftTerm Γ) m) (E : Edges Γ) (L : LocalLifetimes Γ)
    (lent : List (LftTerm Γ)) : Prop :=
  ∃ target, sig.externalSyntax selected = some target ∧
    ExternalSat (freshCallEdges lent ++ E.replace Substitution.weakenLft)
      (L.replace Substitution.weakenLft) target

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
