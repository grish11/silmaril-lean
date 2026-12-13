module

public import Silmaril.Proofs.Semantics.Pomset.Substitution.Basic

public section

namespace Silmaril.Proofs.Semantics.Pomset.Substitution

open Silmaril.Semantics Silmaril.Semantics.Pomset

universe u v w
variable {A : Type v} {B : Type w}

def distribute (P Q : Pomset.{u} A) (f : A → Pomset.{u} B) :
    ((P.concat Q).bind f).E ≃ (P.bind f).E ⊕ (Q.bind f).E where
  toFun
    | ⟨.inl i, x⟩ => .inl ⟨i, x⟩
    | ⟨.inr j, x⟩ => .inr ⟨j, x⟩
  invFun
    | .inl p => ⟨.inl p.1, p.2⟩
    | .inr p => ⟨.inr p.1, p.2⟩
  left_inv := by rintro ⟨i | j, x⟩ <;> rfl
  right_inv := by rintro (p | p) <;> rfl

def concatIso (P Q : Pomset.{u} A) (f : A → Pomset.{u} B) :
    Iso ((P.concat Q).bind f) ((P.bind f).concat (Q.bind f)) where
  toEquiv := distribute P Q f
  label_eq := by rintro ⟨i | j, x⟩ <;> rfl
  lt_iff := by
    rintro ⟨i | i, x⟩ ⟨j | j, y⟩
    · change (P.bind f).lt ⟨i, x⟩ ⟨j, y⟩ ↔ _
      constructor <;> rintro (h | ⟨e, h⟩)
      all_goals first | exact .inl h | cases e; exact .inr ⟨rfl, h⟩
    · exact ⟨.inl, fun _ => True.intro⟩
    · exact ⟨.inl, fun h => h.elim id (fun ⟨e, _⟩ => by cases e)⟩
    · change (Q.bind f).lt ⟨i, x⟩ ⟨j, y⟩ ↔ _
      constructor <;> rintro (h | ⟨e, h⟩)
      all_goals first | exact .inl h | cases e; exact .inr ⟨rfl, h⟩

def parIso (P Q : Pomset.{u} A) (f : A → Pomset.{u} B) :
    Iso ((P.par Q).bind f) ((P.bind f).par (Q.bind f)) where
  toEquiv := distribute P Q f
  label_eq := by rintro ⟨i | j, x⟩ <;> rfl
  lt_iff := by
    rintro ⟨i | i, x⟩ ⟨j | j, y⟩
    · exact (concatIso P Q f).lt_iff ⟨.inl i, x⟩ ⟨.inl j, y⟩
    · exact ⟨.inl, fun h => h.elim id (fun ⟨e, _⟩ => by cases e)⟩
    · exact ⟨.inl, fun h => h.elim id (fun ⟨e, _⟩ => by cases e)⟩
    · exact (concatIso P Q f).lt_iff ⟨.inr i, x⟩ ⟨.inr j, y⟩

/-- Paper-style sequencing distributes if substitution leaves the
finiteness test on the left carrier unchanged. -/
noncomputable def seqIso (P Q : Pomset.{u} A) (f : A → Pomset.{u} B)
    (stable : Finite P.E ↔ Finite (P.bind f).E) :
    Iso ((P.seq Q).bind f) ((P.bind f).seq (Q.bind f)) := by
  classical
  by_cases h : Finite P.E
  · exact (congr (Pomset.seqOfFinite P Q h) (fun a => Iso.refl (f a))).trans
      ((concatIso P Q f).trans (Pomset.seqOfFinite _ _ (stable.mp h)).symm)
  · exact (congr (Pomset.seqOfInfinite P Q h) (fun a => Iso.refl (f a))).trans
      (Pomset.seqOfInfinite _ _ (mt stable.mpr h)).symm

end Silmaril.Proofs.Semantics.Pomset.Substitution
