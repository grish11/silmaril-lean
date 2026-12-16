module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Entry.Thms
public import Silmaril.SSA.IndexedProducts.Presentations
public import Silmaril.SSA.IndexedProducts.Signatures

/-!
# Written primitive endpoints for the ordered flat entry institution

Keep the full native arrow, including its bottom-preserving Boolean
effect map. Source and target types are compared after expansion.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Signatures

open Silmaril.Isotope CategoryTheory
open LambdaSSA.Semantics.Interaction.Typed LambdaSSA.Semantics.Interaction.Typed.Ordered
open IndexedProducts (Shape Split)
open Silmaril.Logic.Institution (Room)

universe u v
variable {κ : Type (u + 1)} {n : Nat} {p : Profile}

/-- The opcode universe is independent of the universe of sorts. -/
structure Written (p : Profile) (κ : Type (u + 1)) where
  Instr : Type v
  src : Instr → Shape p κ
  trg : Instr → Shape p κ
  effects : HasEff Instr Bool

def Written.expand (P : Written.{u,v} p κ) : FlatInstitution.Signature.{u,v} κ :=
  @FlatInstitution.Signature.mk κ P.Instr ⟨Shape.expand ∘ P.src, Shape.expand ∘ P.trg⟩ P.effects

def Written.quote (p : Profile) (P : FlatInstitution.Signature.{u,v} κ) : Written.{u,v} p κ :=
  ⟨P.Instr, Shape.quote p ∘ P.hasTy.src, Shape.quote p ∘ P.hasTy.trg, P.hasEff⟩

@[simp] theorem Written.expand_quote (p : Profile) (P : FlatInstitution.Signature.{u,v} κ) :
    (quote p P).expand = P :=
  congrArg₂ (fun a b => @FlatInstitution.Signature.mk κ P.Instr ⟨a, b⟩ P.hasEff)
    (funext fun i => Shape.expand_quote p (P.hasTy.src i))
    (funext fun i => Shape.expand_quote p (P.hasTy.trg i))

def split (p : Profile) (κ : Type (u + 1)) :
    Split (Written.{u,v} p κ) (FlatInstitution.Signature.{u,v} κ) :=
  ⟨Written.expand, Written.quote p, Written.expand_quote p⟩

/-- All native maps between the expanded signatures, including noninjective opcode maps. -/
abbrev Sign (p : Profile) (κ : Type (u + 1)) := (split.{u,v} p κ).Sign

def equivalence (p : Profile) (κ : Type (u + 1)) : Sign.{u,v} p κ ≌ FlatInstitution.Signature κ :=
  (split p κ).signatureEquivalence

variable [AtomValues κ] (Events : Type u → Type u) (p q : Profile) (β : BoundCtx (Ty κ) n)

/-- The shared entry context is fixed. Only the primitive signature varies. -/
def roomFunctor : Sign.{u,v} p κ ⥤ Room :=
  (equivalence p κ).functor ⋙ Entry.roomFunctor Events p β

def toNative : roomFunctor.{u,v} Events p β ≅
    (equivalence p κ).functor ⋙ EntryInstitution.roomFunctor Events β :=
  (split p κ).reindexIso (Entry.toNative Events p β)

def compare : roomFunctor.{u,v} Events p β ≅
    ((equivalence p κ).trans (equivalence q κ).symm).functor ⋙ roomFunctor Events q β :=
  (split p κ).reindexIso (Entry.compare Events p q β) ≪≫
    Functor.isoWhiskerLeft (equivalence p κ).functor
      ((equivalence q κ).invFunIdAssoc (Entry.roomFunctor Events q β)).symm

/-- Reindexing retains the native reduct on both models and arrows. -/
theorem reduct {P Q : Sign.{u,v} p κ} (g : P ⟶ Q) :
    ((roomFunctor Events p β).map g).mod = FlatInstitution.reductFunctor Events g.hom := rfl

theorem map_cls {P Q : Sign.{u,v} p κ} (g : P ⟶ Q) (s : Entry.Sentence p (Written.expand P) β) :
    ((roomFunctor Events p β).map g).sen s.cls = (s.map g.hom).cls :=
  Entry.map_cls Events g.hom s

/-- Both the sentence translation and the model functor return along the signature unit. -/
theorem roundTrip (P : Sign.{u,v} p κ) :
    (toNative Events p β).hom.app P ≫
      (IndexedProducts.reverseIso (equivalence p κ) (toNative Events p β)).hom.app
        ((equivalence p κ).functor.obj P) =
      (roomFunctor Events p β).map ((equivalence p κ).unit.app P) :=
  IndexedProducts.forward_reverse _ _ P

theorem nativeRoundTrip (P : FlatInstitution.Signature.{u,v} κ) :
    (IndexedProducts.reverseIso (equivalence p κ) (toNative Events p β)).hom.app P ≫
      (toNative Events p β).hom.app ((equivalence p κ).inverse.obj P) =
      (EntryInstitution.roomFunctor Events β).map ((equivalence p κ).counitInv.app P) :=
  IndexedProducts.reverse_forward _ _ P

end Silmaril.SSA.IndexedLambdaSSA.Flat.Signatures
