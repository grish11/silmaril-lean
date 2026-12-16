module

public import Silmaril.SSA.NominalResumptions.Data
import Silmaril.Proofs.SSA.NominalResumptions.Data

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits


open ResumptionModel Frames
open scoped Pointwise
variable {A : Type} [DecidableEq A] [Infinite A]
  (D : Frames A) {X Y Z : NomSet A}

namespace Frames

theorem push_injective (f : X ⟶ Y) (hf : Function.Injective f) : Function.Injective (D.push f) :=
  Proofs.push_inj D f hf

theorem legal_push (f : X ⟶ Y) {s : D.Data X} (h : D.Legal s) : D.Legal (D.push f s) :=
  Proofs.legal_push D f h

theorem legal_pull (f : X ⟶ Y) (hf : Function.Injective f) {s : D.Data X}
    (h : D.Legal (D.push f s)) : D.Legal s :=
  Proofs.legal_pull D f hf h

theorem legal_rename (π : FinPerm A) {s : D.Data X} (h : D.Legal s) : D.Legal (π • s) :=
  Proofs.legal_rename D π h

theorem push_rename (f : X ⟶ Y) (π : FinPerm A) (s : D.Data X) :
    D.push f (π • s) = π • D.push f s :=
  Proofs.push_rename D f π s

theorem push_id (s : D.Data X) : D.push (𝟙 X) s = s :=
  Proofs.push_id D s

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : D.Data X) :
    D.push (f ≫ g) s = D.push g (D.push f s) :=
  Proofs.push_comp D f g s

instance : Nominal A (D.Segment X) where
  smul π s := ⟨π • s.val, legal_rename D π s.property⟩
  one_smul s := Subtype.ext (one_smul _ s.val)
  mul_smul π σ s := Subtype.ext (mul_smul π σ s.val)
  exists_supports s := by
    obtain ⟨b, h⟩ := s.property.named
    exact ⟨b, fun π hp => Subtype.ext (h π hp)⟩

/-- Direct image under restriction. The result map never changes the
frame word, coverage, divergence, or fault. -/
@[implicit_reducible] def functor : NomSet A ⥤ NomSet A where
  obj X := nominalSet A (D.Segment X)
  map f := ⟨fun s => ⟨D.push f s.val, D.legal_push f s.property⟩,
    fun π s => Subtype.ext (push_rename D f π s.val), fun _ => rfl⟩
  map_id _ := Hom.ext fun s => Subtype.ext (push_id D s.val)
  map_comp f g := Hom.ext fun s => Subtype.ext (push_comp D f g s.val)

theorem keepsInjections : KeepsInjections D.functor :=
  fun f hf _ _ e => Subtype.ext (D.push_injective f hf (congrArg Subtype.val e))

/-- The resumption layer over one fixed model and result object. -/
abbrev layer (Fml X : NomSet A) := heads Fml X ⋙ D.functor

end Frames

end Silmaril.SSA.NominalResumptions
