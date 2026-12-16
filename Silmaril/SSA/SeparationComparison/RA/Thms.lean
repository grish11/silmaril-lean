module

public import Silmaril.SSA.Krishnaswami.Model.RAModel.Thms
import Silmaril.Proofs.SSA.SeparationComparison.Effects

/-! Silmaril companion results for Neel Krishnaswami's *ssa-v2*,
`notes/lab-assertions-par.md` §9. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison
open Nom SepAlg Machine RA
open scoped Pointwise

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 𝕍]

/-- A nonfaulting read tree can violate both effect predicates, even with identical payloads. -/
theorem read_effects {τ x : 𝔸} (hne : τ ≠ x) (v : 𝕍) :
    let a : (raSig 𝔸 𝕍).Act := ⟨RKind.read, (τ, x)⟩
    let M := raMachine 𝔸 𝕍
    ∃ w, M.step a w ≠ none ∧ ¬ M.Det (Tree.op a) {w} ∧ ¬ M.Ro (Tree.op a) {w} :=
  Proofs.read_effects hne v

/-- Copying a view cell is deterministic modulo the bound name of the new cell. -/
theorem fork_det (τ : 𝔸) :
    let a : (raSig 𝔸 𝕍).Act := ⟨RKind.fork, τ⟩
    (raMachine 𝔸 𝕍).Det (Tree.op a) {h | ∃ V, h.val τ = some (.view V)} :=
  Proofs.fork_det τ

/-- Merging two distinct owned view cells is deterministic in every frame. -/
theorem join_det {τ τ' : 𝔸} (hn : τ ≠ τ') :
    let a : (raSig 𝔸 𝕍).Act := ⟨RKind.join, (τ, τ')⟩
    (raMachine 𝔸 𝕍).Det (Tree.op a) {h | ∃ V U, h.val τ = some (.view V) ∧ h.val τ' = some (.view U)} :=
  Proofs.join_det hn

end SSA.SeparationComparison
