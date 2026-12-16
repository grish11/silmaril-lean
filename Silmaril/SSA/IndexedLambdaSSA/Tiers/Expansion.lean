module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Expansion

/-! # Exact binary readback of indexed LetSeq and LetCase -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers

open Silmaril.Isotope

variable {p : Profile} {ν Φ Ψ : Type*} {n : Nat}

theorem fits_map (s : Bool) (g : Φ → Ψ) (a : Iter p ν Φ n) :
    Fits s (a.mapInstr g) ↔ Fits s a :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.fits_map s g a

namespace Seq

open LetSeq.LocallyNameless (Tm)

theorem embed_injective : Function.Injective (embed : Tm ν Φ n → _) :=
  Morphism.CaseIter.embed_injective.comp Morphism.SeqCase.embed_injective

def Term.lower (a : Term p ν Φ n) : Tm ν Φ n := expand a.val a.property

theorem fits_quote (p : Profile) (a : Tm ν Φ n) : Fits false (Iter.quote p (embed a)) :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.seq_quote p a

def quote (p : Profile) (a : Tm ν Φ n) : Term p ν Φ n :=
  ⟨Iter.quote p (embed a), fits_quote p a⟩

theorem embed_lower (a : Term p ν Φ n) : embed a.lower = a.val.expand :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.seq_expand _ _

@[simp] theorem lower_quote (p : Profile) (a : Tm ν Φ n) : (quote p a).lower = a :=
  embed_injective ((embed_lower _).trans (Iter.expand_quote p (embed a)))

def Term.map (g : Φ → Ψ) (a : Term p ν Φ n) : Term p ν Ψ n :=
  ⟨a.val.mapInstr g, (fits_map false g a.val).mpr a.property⟩

theorem lower_map (g : Φ → Ψ) (a : Term p ν Φ n) : (a.map g).lower = a.lower.mapInstr g := by
  apply embed_injective
  rw [embed_lower, Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.seq_map, embed_lower]
  exact Iter.expand_mapInstr g a.val

end Seq

namespace Case

open LetCase.LocallyNameless (Tm)
open Morphism.CaseIter (embed embed_injective)

def Term.lower (a : Term p ν Φ n) : Tm ν Φ n := expand a.val a.property

theorem fits_quote (p : Profile) (a : Tm ν Φ n) : Fits true (Iter.quote p (embed a)) :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.case_quote p a

def quote (p : Profile) (a : Tm ν Φ n) : Term p ν Φ n :=
  ⟨Iter.quote p (embed a), fits_quote p a⟩

theorem embed_lower (a : Term p ν Φ n) : embed a.lower = a.val.expand :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.case_expand _ _

@[simp] theorem lower_quote (p : Profile) (a : Tm ν Φ n) : (quote p a).lower = a :=
  embed_injective ((embed_lower _).trans (Iter.expand_quote p (embed a)))

def Term.map (g : Φ → Ψ) (a : Term p ν Φ n) : Term p ν Ψ n :=
  ⟨a.val.mapInstr g, (fits_map true g a.val).mpr a.property⟩

theorem lower_map (g : Φ → Ψ) (a : Term p ν Φ n) : (a.map g).lower = a.lower.mapInstr g := by
  apply embed_injective
  rw [embed_lower, Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.case_map, embed_lower]
  exact Iter.expand_mapInstr g a.val

end Case
end Silmaril.SSA.IndexedLambdaSSA.Tiers
