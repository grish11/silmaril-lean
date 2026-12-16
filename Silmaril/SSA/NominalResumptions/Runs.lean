module

public import Silmaril.SSA.NominalResumptions.Bound
import Silmaril.Proofs.SSA.NominalResumptions.Bound

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Early
open ResumptionModel
variable {A W X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {S : ActSig.{0}}

theorem bounded_leafExits [Nominal A W] (t : Tree S.R X) (s : Set (List W × Res A (X × W)))
    (hs : s ⊆ leafExits t) : Bounded (Code A W S) s :=
  Proofs.bounded_leafExits t s hs

variable [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]

/-- All fitting words and all compatible restrictions are covered. The
auxiliary environment states do not occur in the early observations. -/
theorem run_mem {M : Machine A S W} {E : Env A W} {H B N : Finset A} {t : Tree S.R X} {x : X}
    {w w' : W} {q q' : E.Q} (h : M.AExits E H t w q B N x w' q')
    (word : List W) (privateNames : Finset A) :
    (word, Res.mk privateNames (x, w')) ∈ leafExits t := by
  obtain ⟨p, hp⟩ := exit_path h
  exact ⟨privateNames, x, w', p, rfl, hp⟩

end Early

end Silmaril.SSA.NominalResumptions
