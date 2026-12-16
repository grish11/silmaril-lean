module

public import Silmaril.SSA.ExecGhost.Support.Defs
import Silmaril.Proofs.SSA.ExecGhost.Support

/-! # Name permutations and uniqueness for decision 45 erasure -/

public section

namespace SSA.ExecGhost

open Nom

variable {𝔸 X : Type} {S : ActSig.{0}} {p : S.Kind → Kind} {t u v : Thread 𝔸 S X}

/-- With inhabited observation sorts there is at most one projection. -/
theorem projects_unique (inhabited : InhabitedObs p) (h : Projects p t u) (k : Projects p t v) :
    u = v :=
  Proofs.projects_unique inhabited h k

/-- With inhabited observation sorts there is at most one erased tree. -/
theorem erases_unique (inhabited : InhabitedObs p) (h : Erases p t u) (k : Erases p t v) :
    u = v :=
  Proofs.erases_unique inhabited h k

variable [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem erases_smul (π : FinPerm 𝔸) (h : Erases p t u) : Erases p (π • t) (π • u) :=
  Proofs.erases_smul π h

theorem erases_supports (inhabited : InhabitedObs p) (h : Erases p t u)
    {D : Set 𝔸} (ht : Supports D t) : Supports D u :=
  Proofs.erases_supports inhabited h ht

theorem projects_smul (π : FinPerm 𝔸) (h : Projects p t u) : Projects p (π • t) (π • u) :=
  Proofs.projects_smul π h

theorem projects_supports (inhabited : InhabitedObs p) (h : Projects p t u)
    {D : Set 𝔸} (ht : Supports D t) : Supports D u :=
  Proofs.projects_supports inhabited h ht

theorem link_smul (π : FinPerm 𝔸) {σ τ : St 𝔸 S X} (h : Link (Erases p) σ τ) :
    Link (Erases p) (π • σ) (π • τ) :=
  Proofs.link_smul π h

theorem projected_link_smul (π : FinPerm 𝔸) {σ τ : St 𝔸 S X} (h : Link (Projects p) σ τ) :
    Link (Projects p) (π • σ) (π • τ) :=
  Proofs.projected_link_smul π h

end SSA.ExecGhost
