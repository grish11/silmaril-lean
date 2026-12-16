module

public import Silmaril.SSA.NominalResumptions.Extension
import Silmaril.Proofs.SSA.NominalResumptions.Coproduct

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

variable {A : Type} [DecidableEq A] {Fml : NomSet A} {T S : Total A}
  (R : Resumptions Fml T)

/-- Simultaneously interpret the base and the thread operations.
The resulting monad morphism preserves the chosen iteration. -/
theorem extend_unique (h : T ⟶ S) (σ : nodes Fml ⟶ (underlying A).obj S) :
    ∃! k : extend R ⟶ S, embed R ≫ k = h ∧ step R ≫ (underlying A).map k = σ :=
  Proofs.extend_unique R h σ

variable [Infinite A]

theorem insertNodes_eq_iff (g : free Fml ⟶ S) (k : extend R ⟶ S) :
    insertNodes R ≫ k = g ↔ step R ≫ (underlying A).map k =
      generator Fml ≫ (underlying A).map g :=
  Proofs.insertNodes_eq_iff R g k

theorem desc_unique (h : T ⟶ S) (g : free Fml ⟶ S) :
    ∃! k : extend R ⟶ S, embed R ≫ k = h ∧ insertNodes R ≫ k = g :=
  Proofs.desc_unique R h g

/-- The resumption monad is the coproduct of the base and the free
complete Elgot monad on thread nodes, in the category `Total A`. -/
noncomputable def coproduct : IsColimit (BinaryCofan.mk (embed R) (insertNodes R)) :=
  BinaryCofan.IsColimit.mk _ (fun h g => (desc_unique R h g).choose)
    (fun h g => (desc_unique R h g).choose_spec.1.1)
    (fun h g => (desc_unique R h g).choose_spec.1.2)
    (fun h g k hk₁ hk₂ => (desc_unique R h g).choose_spec.2 k ⟨hk₁, hk₂⟩)

/-- Bounded observations supply the required coalgebras. No finality
assumption on the target monad is needed. -/
theorem Display.hasBinaryCoproduct (E : Display T.obj.monad.toFunctor) (Fml : NomSet A) :
    HasBinaryCoproduct T (free Fml) :=
  HasColimit.mk ⟨_, coproduct (E.resumptions Fml)⟩

end Silmaril.SSA.NominalResumptions
