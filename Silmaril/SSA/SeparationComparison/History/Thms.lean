module

public import Silmaril.SSA.SeparationComparison.History.Defs
import Silmaril.Proofs.SSA.SeparationComparison.History.Atomic

/-! Atomic invariant restoration on two cells of Neel Krishnaswami's
release/acquire machine. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.History
open Nom SepAlg Machine RA

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {D : Finset A} {τ x : A} {U : View A} {h : WStore A V} {P : V → Prop}

/-- Read a permitted value while preserving the shared history invariant. -/
theorem read_safe (hu : h.1.val τ = some (.view U))
    (sa : supp (⟨RKind.read, (τ, x)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (Tree.op ⟨RKind.read, (τ, x)⟩) h
      (fun _ => Post τ U fun v _ => P v) :=
  Proofs.read_safe hu sa

/-- Publish a permitted value strictly ahead of the private view. -/
theorem write_safe {v : V} (hv : P v) (hu : h.1.val τ = some (.view U))
    (sa : supp (⟨RKind.write, (τ, x, v)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (Tree.op ⟨RKind.write, (τ, x, v)⟩) h
      (fun _ => Post τ U fun _ K => U.ts x < K.ts x) :=
  Proofs.write_safe hv hu sa

/-- Success advances the private timestamp. Failure witnesses a permitted mismatch. -/
theorem cas_safe {test v : V} (hv : P v) (hu : h.1.val τ = some (.view U))
    (sa : supp (⟨RKind.cas, (τ, x, test, v)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (Tree.op ⟨RKind.cas, (τ, x, test, v)⟩) h
      (fun _ => Post τ U fun b K => (b = true ∧ P test ∧ U.ts x < K.ts x) ∨
        (b = false ∧ ∃ u, P u ∧ u ≠ test)) :=
  Proofs.cas_safe hv hu sa

end SSA.SeparationComparison.History
