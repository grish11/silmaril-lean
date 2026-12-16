module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Naturality
import Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Full

/-! # All first-order blocks between data contexts can be read back -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIR.Institution CategoryTheory

variable {S : Vocabulary} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty} {s : S.Ty}

theorem direct_surjective : Function.Surjective (direct (S := S) (Γ := Γ) (s := s)) :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.direct_surjective

/-- In a data context even a function-valued result is forced to be closed
over the ambient inputs. This fails if the ambient context can contain functions. -/
theorem freeze_surjective :
    Function.Surjective (freeze (S := S) (Θ := data ∘ Γ) (Γ := Δ) (s := s)) :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.freeze_surjective

theorem lower_surjective : Function.Surjective (lower (S := S) (Γ := Γ) (Δ := Δ)) := by
  intro b
  choose u hu using fun i => direct_surjective (b i)
  exact ⟨u, funext hu⟩

instance (S : Vocabulary) : (syntaxFunctor S).Full := ⟨fun b => lower_surjective b⟩

/-- No compiler-image condition on the first-order expression blocks. -/
noncomputable def firstOrder : Block S Γ Δ ≃ Block (target S) (data ∘ Γ) (data ∘ Δ) :=
  Equiv.ofBijective lower ⟨lower_injective, lower_surjective⟩

end SSA.Indexed.MLIR.Regions
