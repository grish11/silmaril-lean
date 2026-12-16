module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Seq
public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Case
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Exact

/-! # Inclusions of the lower tiers with selected derivations -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers

open Silmaril.Isotope CategoryTheory
open Silmaril.Isotope.Institution (InstrSig)
open Theory Semantics

universe u v
variable {p : Profile} {ν Φ : Type*} {n : Nat}

theorem Fits.withSums {a : Iter p ν Φ n} (h : Fits false a) : Fits true a := by
  induction a <;> simp_all [Fits]

def Seq.Term.toCase (a : Seq.Term p ν Φ n) : Case.Term p ν Φ n :=
  ⟨a.val, a.property.withSums⟩

theorem Seq.lower_toCase (a : Seq.Term p ν Φ n) :
    a.toCase.lower = Morphism.SeqCase.embed a.lower :=
  Morphism.CaseIter.embed_injective ((Case.embed_lower a.toCase).trans (Seq.embed_lower a).symm)

variable {τ ε ν : Type u} [DecidableEq ν] [TypeFormers τ]
  {Γ : Ctx ν τ} {P : InstrSig τ ε} {i : TypingIndex τ}

/-- Embed the chosen derivation while preserving the written spelling. -/
def Seq.toCase (a : Seq.Side p Γ P i) : Case.Side p Γ P i where
  term := a.term.toCase
  native := ⟨Morphism.SeqCase.embed a.native.1, Morphism.SeqCase.derivation a.native.2⟩
  agrees := (lower_toCase a.term).trans (congrArg Morphism.SeqCase.embed a.agrees)

/-- The exact LetIter interface additionally checks the spelling itself. -/
def Case.toIter (a : Case.Side p Γ P i) (h : Iter.Typed Γ i.bound a.term.val i.result) :
    Institution.Exact.Side p Γ P i where
  term := a.term.val
  typed := h
  native := ⟨Morphism.CaseIter.embed a.native.1, Morphism.CaseIter.derivation a.native.2⟩
  agrees := (embed_lower a.term).symm.trans (congrArg Morphism.CaseIter.embed a.agrees)

variable (p Γ)

/-- The algebra reduct restricts the available syntax operations. -/
def seqCase : Seq.algebra (ε := ε) p Γ ⟶ Case.algebra p Γ :=
  (Seq.algebraIso p Γ).hom ≫ Isotope.Institution.seqCaseRho Γ ≫ (Case.algebraIso p Γ).inv

def caseIter : Case.algebra (ε := ε) p Γ ⟶ Institution.Exact.algebra p Γ :=
  (Case.algebraIso p Γ).hom ≫ Isotope.Institution.caseIterRho Γ ≫ (Institution.Exact.algebraIso p Γ).inv

variable (D : τ → Type v) [ProductModel D] [UnitModel D] [CoproductModel D]

/-- The relational reduct is the identity on primitive relations and inclusions. -/
def seqCaseRel : Seq.relational (ε := ε) p Γ D ⟶ Case.relational p Γ D :=
  (Seq.relationalIso p Γ D).hom ≫ Isotope.Institution.Relational.seqCaseRho Γ D ≫
    (Case.relationalIso p Γ D).inv

def caseIterRel : Case.relational (ε := ε) p Γ D ⟶ Institution.Exact.relational p Γ D :=
  (Case.relationalIso p Γ D).hom ≫ Isotope.Institution.Relational.caseIterRho Γ D ≫
    (Institution.Exact.relationalIso p Γ D).inv

variable {p Γ}

theorem seqCase_equate (a b : Seq.Side p Γ P i) :
    ((seqCase p Γ).app P).sen (Seq.equate a b) = Case.equate (Seq.toCase a) (Seq.toCase b) :=
  (Case.equations p Γ P).symm_apply_eq.mpr (Isotope.Institution.Relational.seqCaseSentence_eq _)

theorem caseIter_equate (a b : Case.Side p Γ P i)
    (ha : Iter.Typed Γ i.bound a.term.val i.result) (hb : Iter.Typed Γ i.bound b.term.val i.result) :
    ((caseIter p Γ).app P).sen (Case.equate a b) = (Case.toIter a ha).equate (Case.toIter b hb) :=
  (Institution.Exact.equations p Γ P).symm_apply_eq.mpr (Isotope.Institution.Relational.caseIterSentence_eq _)

theorem seqCaseRel_sen : ((seqCaseRel p Γ D).app P).sen = ((seqCase p Γ).app P).sen := rfl

theorem caseIterRel_sen : ((caseIterRel p Γ D).app P).sen = ((caseIter p Γ).app P).sen := rfl

end Silmaril.SSA.IndexedLambdaSSA.Tiers
