module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Signature
public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Separation
import Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.Execution

/-! # Evaluating the generated first-order code -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIR.Institution

variable {S : Vocabulary} {n m l : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}
    {Θ : Fin l → Wire S} {s : S.Ty} (M : Model S)

/-- A compiled yield is the entire function of its own parameters.
Its denotation is independent of the ambient assignment. -/
theorem denote_freeze (t : Term S Γ s) (x : Assignment (carrier M) Θ) :
    (freeze t).denote (standard M) x = t.denote M :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.denote_freeze M t x

theorem denote_direct (t : Term S Γ s) (x : Assignment M.carrier Γ) :
    (direct t).denote (standard M) x = t.denote M x :=
  Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions.denote_direct M t x

theorem satisfaction (e : Equation S) : (equation e).Holds (standard M) ↔ e.Holds M :=
  forall_congr' fun x => forall_congr' fun i =>
    iff_of_eq (congrArg₂ Eq (denote_direct M (e.lhs i) x) (denote_direct M (e.rhs i) x))

theorem lower_injective : Function.Injective (lower (S := S) (Γ := Γ) (Δ := Δ)) := by
  intro x y h
  let e : Equation S := ⟨_, _, Γ, Δ, x, y⟩
  exact (probe_iff e).mp ((satisfaction _ e).mp (fun z i => congrArg (fun b => (b i).denote _ z) h))

end SSA.Indexed.MLIR.Regions
