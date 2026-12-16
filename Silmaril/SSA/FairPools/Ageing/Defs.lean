module

public import Silmaril.SSA.FairPools.Thms

/-!
# Enabled-only ageing on Neel Krishnaswami's source pools

The blocking lock table restricts the possible changes of eligibility.
Stage 9, *ssa-v2*, fork plan §4.2.
-/

@[expose] public section
universe u
namespace SSA.FairPools
open Nom
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]

/-- A request at a blocking acquire in the source scheduler. -/
def Requests (s : St A S X) (i : Thr A) (ℓ : A) : Prop :=
  ∃ κ, s.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ)

/-- The enabled-only integer rule, storing a priority for every
present thread, including those unable to take a turn. -/
def Aged (p : ℕ → St A S X × W) (a : ℕ → Thr A) : Prop :=
  ∃ z, Ageing (fun k => (p k).1.threads) (fun k => (p k).1.enabled) a z

/-- A finite prefix of the integer rule, ending before turn `t`.
No assumptions are made about the population after the final reset. -/
def AgePrefix {ι : Type*} [DecidableEq ι] (P E : ℕ → Finset ι) (pick : ℕ → ι) (t : ℕ) : Prop :=
  ∃ z : ℕ → ι → ℤ, (∀ i ∈ P 0, 0 ≤ z 0 i) ∧
    ∀ n, n < t → E n ⊆ P n ∧ pick n ∈ E n ∧ (∀ i ∈ E n, z n (pick n) ≤ z n i) ∧
      ∀ i ∈ P (n+1), if i ∉ P n ∨ i = pick n then 0 ≤ z (n+1) i
        else z (n+1) i = if i ∈ E n then z n i - 1 else z n i

end SSA.FairPools
