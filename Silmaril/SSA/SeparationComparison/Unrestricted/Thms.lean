module

public import Silmaril.SSA.RAMovingFrame.Thms
public import Silmaril.SSA.SeparationComparison.Frames.Thms
import Silmaril.Proofs.SSA.SeparationComparison.Unrestricted.Temporary
import Silmaril.Proofs.SSA.SeparationComparison.Unrestricted.Composition

/-! Two-way tests for Neel Krishnaswami's *ssa-v2*, concurrent (A3).
New Silmaril proofs on the original RA machine. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Unrestricted
open Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ : A} {h : WStore A V} {U : View A} {z : X}

/-- Copying and immediately collecting a view agrees with returning the same
value even over unrestricted environments, if its names occur in the part. -/
theorem temporary_agree (key : h.val.val τ = some (.view U)) (hz : supp (𝔸 := A) z ⊆ supp h) :
    (raW A V).AgreeAlong (Tree.ret z) (temporary τ (Tree.ret z)) h :=
  Proofs.temporary_agree key hz

/-- The prefixes agree in all four tests. After the common continuation,
one labelled sequence distinguishes them above any proposed finite name bound. -/
theorem bind_failure :
    let M := raW ℕ Unit
    let c := (Tree.ret () : Tree (raSig ℕ Unit).R Unit)
    let d := temporary 0 c
    let k := fun _ : Unit => joinThen 0 1 c
    ∃ h, M.AgreeAlong c d h ∧ ¬ M.AgreeAlong (c.bind k) (d.bind k) h ∧
      ∀ s : Finset ℕ, ∃ D f e, s ⊆ D ∧ (line f e).Fits h (0 : ℕ) ∧
        M.AInfs (line f e) D (c.bind k) h (0 : ℕ) ∧
        ¬ M.AInfs (line f e) D (d.bind k) h (0 : ℕ) :=
  Proofs.bind_failure

/-- Supported safe rounds that restore the invariant and agree in every
environment can iterate to trees that agree only under the named tests. -/
theorem dagger_failure :
    let M := raW ℕ Unit
    let c := Tree.dagger (releaseBody false) false
    let d := Tree.dagger (releaseBody true) false
    ∃ (h : WStore ℕ Unit) (s : Finset ℕ),
      (∀ a, FunSupports (↑s : Set ℕ) (releaseBody a)) ∧
      (∀ a i, ¬ M.Faults (releaseBody a i) h) ∧
      (∀ a i B z k, M.Exits (releaseBody a i) h B (.inr z) k → k = h) ∧
      (∀ i, M.AgreeAlong (releaseBody false i) (releaseBody true i) h) ∧
      M.AgreeNom (s ∪ supp false ∪ supp h) c d h ∧ ¬ M.AgreeAlong c d h :=
  Proofs.dagger_failure

end SSA.SeparationComparison.Unrestricted
