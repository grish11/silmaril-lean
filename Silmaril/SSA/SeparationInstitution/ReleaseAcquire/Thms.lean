module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Contracts
import Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire.Reflection

/-! # Exact comparison and framing of release/acquire contracts -/

public section

namespace Silmaril.SSA.SeparationInstitution.ReleaseAcquire

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {μ : Mode} {names : Finset A} {c : (Std.thr A).Tr X} {P F : Set (Heap A)} {Q : Set (X × Heap A)}

/-- Every heap split is realized by an initial history. Reflection at
empty input support recovers the framed standard contract, including
absence of blocking in total mode. -/
theorem Runs.standard (hr : Runs μ ∅ c P Q) : Standard μ c P Q :=
  Proofs.SSA.SeparationInstitution.ReleaseAcquire.reflect hr

theorem runs_iff_standard :
    Runs μ ∅ c P Q ↔ CertifiedOn ∅ c P ∧ Standard μ c P Q :=
  ⟨fun h => ⟨h.certified, h.standard⟩, fun h => h.2.transfer h.1⟩

/-- Reassociate the extra heap part into the outside frame. Visibility
of the larger part implies visibility of the smaller one. -/
theorem CertifiedOn.frame (hc : CertifiedOn names c P) : CertifiedOn names c (star P F) :=
  Proofs.SSA.SeparationInstitution.ReleaseAcquire.certified_frame hc

/-- Frame the execution contract itself, even without a syntactic
typing derivation. Both frame and post must have finite support. -/
theorem Runs.frame {sQ sF : Finset A} (hr : Runs μ ∅ c P Q)
    (hQ : Supports (↑sQ : Set A) Q) (hF : Supports (↑sF : Set A) F) :
    Runs μ ∅ c (star P F) (starPost Q F) := by
  apply Standard.transfer (hc := hr.certified.frame)
  have ht := (Native.runs_iff ..).mp hr.standard
  cases μ <;> exact (Native.runs_iff ..).mpr (ht.frame hQ hF)

end Silmaril.SSA.SeparationInstitution.ReleaseAcquire
