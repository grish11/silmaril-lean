module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Execution
import Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Naturality

/-! # Lowering commutes with typed renaming and block substitution -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIR.Institution CategoryTheory

variable {S T : Vocabulary} {m n l : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}
    {Θ : Fin l → Wire S} {Ξ : Fin m → Wire S} {s : S.Ty}

theorem freeze_map (f : S ⟶ T) (t : Term S Γ s) :
    (freeze (Θ := Θ) t).map (rename f) = freeze (Θ := Wire.map f ∘ Θ) (t.map f) :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.freeze_map f t

theorem direct_map (f : S ⟶ T) (t : Term S Γ s) :
    (direct t).map (rename f) = direct (t.map f) :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.direct_map f t

theorem equation_map (f : S ⟶ T) (e : Equation S) :
    (equation e).map (rename f) = equation (e.map f) :=
  congrArg₂ (Equation.mk _ _ _ _) (funext fun i => direct_map f (e.lhs i))
    (funext fun i => direct_map f (e.rhs i))

theorem freeze_subst (σ : Block (target S) Ξ Θ) (t : Term S Γ s) :
    (freeze t).subst σ = freeze (Θ := Ξ) t :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.freeze_subst σ t

theorem direct_subst (σ : Block S Δ Γ) (t : Term S Γ s) :
    (direct t).subst (lower σ) = direct (t.subst σ) :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.direct_subst σ t

/-- A faithful functor on raw expression blocks, preserving simultaneous substitution. -/
def syntaxFunctor (S : Vocabulary) : Syntax.Context S ⥤ Syntax.Context (target S) where
  obj Γ := ⟨Γ.length, data ∘ Γ.ty⟩
  map := lower
  map_id _ := rfl
  map_comp σ τ := funext fun i => (direct_subst σ (τ i)).symm

instance (S : Vocabulary) : (syntaxFunctor S).Faithful := ⟨fun h => lower_injective h⟩

theorem syntax_denote (M : Model S) :
    syntaxFunctor S ⋙ Syntax.denote (standard M) = Syntax.denote M :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ σ =>
    congrArg TypeCat.ofHom (funext fun x => funext fun i => denote_direct M (σ i) x))

end SSA.Indexed.MLIR.Regions
