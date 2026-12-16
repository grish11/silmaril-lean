module

public import Silmaril.SSA.IndexedParallel.Lower.Institution
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Signatures

/-! # Indexed instruction interfaces over arbitrary native types -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel.Lower.Profiles

open CategoryTheory Silmaril.Isotope Semantics
open Silmaril.Isotope.Institution (InstrSig)
open Parallel (Tier CaseTypes Control)
open Parallel.Institution (observation)
open IndexedProducts (Profile Spelling Split)
open IndexedLambdaSSA.Signatures (recode)

universe u v w

/-- Over abstract types we can group native types without decomposing them.
The sequential tier admits products even when there is no sum type former. -/
inductive Interface (t : Tier) (p : Profile) (τ : Type u) where
  | native (A : τ)
  | prod {k} (s : Spelling p k) (fields : Fin k → Interface t p τ)
  | sum (h : t.HasCase) {k} (s : Spelling p k) (arms : Fin k → Interface t p τ)

def Interface.expand {t : Tier} {p : Profile} {τ : Type u}
    [HasProduct τ] [HasUnit τ] [CaseTypes t τ] : Interface t p τ → τ
  | .native A => A
  | .prod _ a => result (fun i => (a i).expand)
  | .sum h _ a => choice h (fun i => (a i).expand)

section Signatures

variable (t : Tier) (p : Profile) (τ ε : Type u) [HasProduct τ] [HasUnit τ] [CaseTypes t τ]

/-- Retain the primitive alphabet and effects, expanding both declared type trees. -/
def split : Split (InstrSig (Interface t p τ) ε) (InstrSig τ ε) where
  expand := recode Interface.expand
  quote := recode Interface.native
  expand_quote _ := rfl

/-- Arrows preserve effects and the two expanded types of each instruction. -/
abbrev Sign := (split t p τ ε).Sign

def equivalence : Sign t p τ ε ≌ InstrSig τ ε :=
  (split t p τ ε).signatureEquivalence

end Signatures

variable {τ ε : Type u} [HasProduct τ] [HasUnit τ] {t : Tier} [CaseTypes t τ]
  {ν : Type w} [DecidableEq ν] {D : τ → Type v} [ProductModel D] [UnitModel D]
  (ht : t ≠ .iter) (C : Control t D Id) (Γ : Ctx ν τ) (p : Profile)
  {S T : Type*} [Category* S] [Category* T] (E : S ≌ InstrSig τ ε)

/-- Use `equivalence t p τ ε` above, or `IndexedLambdaSSA.Signatures.equivalence`
for free simple types with recursive quotation down to atoms. -/
abbrev presented := E.functor ⋙ institution ht C Γ p

def forward : presented ht C Γ p E ≅ E.functor ⋙ observation ht C Γ :=
  Functor.isoWhiskerLeft E.functor (toNative ht C Γ p)

def backward : observation ht C Γ ≅ E.inverse ⋙ presented ht C Γ p E :=
  IndexedProducts.reverseIso E (forward ht C Γ p E)

/-- Equality of corridors includes the sentence function and the full model functor. -/
theorem roundTrip (X : S) :
    (forward ht C Γ p E).hom.app X ≫ (backward ht C Γ p E).hom.app (E.functor.obj X) =
      (presented ht C Γ p E).map (E.unit.app X) :=
  IndexedProducts.forward_reverse E _ X

theorem nativeRoundTrip (Y : InstrSig τ ε) :
    (backward ht C Γ p E).hom.app Y ≫ (forward ht C Γ p E).hom.app (E.inverse.obj Y) =
      (observation ht C Γ).map (E.counitInv.app Y) :=
  IndexedProducts.reverse_forward E _ Y

/-- Change both the term profile and the instruction interfaces. -/
def between (q : Profile) (F : T ≌ InstrSig τ ε) :
    presented ht C Γ p E ≅ (E.trans F.symm).functor ⋙ presented ht C Γ q F :=
  forward ht C Γ p E ≪≫ Functor.isoWhiskerLeft E.functor (backward ht C Γ q F)

end Silmaril.SSA.IndexedParallel.Lower.Profiles
