module

import Silmaril.SSA.RunInvariance.Thms

/-! Exercises Neel Krishnaswami's actual pool triples. -/

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

-- Any knowledge-sensitive post and stop clause survive. Heap equality at
-- segment exits lifts to equality of the entire part on runs.
example {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml X : Type u} [Nominal 𝔸 Fml]
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hv : Pool.ValidRuns M sem Post Sp D c p)
    (he : M.EndsIn (fun _ => {y | y.2 = p.1}) D c p.1) :
    Pool.ValidRuns M sem (fun K => {y | y ∈ Post K ∧ y.2 = p}) Sp D c p := by
  have h := RunInvariance.validRuns_of_ends hv he (fun _ _ _ => subset_rfl)
  exact h.conseq (fun _ _ h => ⟨h.1, Prod.ext h.2.1 h.2.2⟩) fun _ => subset_rfl

end SSA
