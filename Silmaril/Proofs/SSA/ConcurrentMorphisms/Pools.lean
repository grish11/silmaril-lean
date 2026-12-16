module

public import Silmaril.SSA.ConcurrentMorphisms.Pools.Defs

/-! From framed steps and sequential triples to first-segment simulation. -/

public section

namespace SSA.ConcurrentMorphisms

open Nom SepAlg Machine Ref.ImplementationMaps
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S H : ActSig} {W Fml : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {ty : Pool.HoleTy 𝔸 W Fml H} {C A : Code H S}
  {P : H.Act → Set W} {Q : (a : H.Act) → Set (H.R a × W)}

namespace Proofs

theorem has_of_triple (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a)
    (hc : Natural (𝔸 := 𝔸) C) (hq : ∀ a, Supports (↑(supp (𝔸 := 𝔸) a) : Set 𝔸) (Q a))
    (ht : ∀ a, M.Triple (C a) (P a) (Q a)) :
    Pool.Fill.Has M sem (heapType P Q) ∅ (filling C) := by
  constructor
  · intro k π _ x
    unfold filling
    rw [Tree.smul_thrF, ← hc]
    rfl
  · intro k x D p _ hx _ hp
    let a : H.Act := ⟨k, x⟩
    have inc : supp (𝔸 := 𝔸) a ⊆ D := by rw [ActSig.supp_act]; exact hx
    have acts : Acts (fun _ => True) (C a) := ⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩
    have safe := Triple.safe hw (fun b _ => hm b) acts (ht a) (hq a)
      (supports_mono inc (natural_support hc a)) inc (show p.1 ∈ P a from hp)
    exact (safe.safeD (sem := sem) p.2 (fun _ => ∅)).conseq (fun _ _ h => h.2) (fun _ => subset_rfl)

theorem tRef (r : Implements M ty C A)
    (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant) (hi : M.NoInvent)
    (hc : Natural (𝔸 := 𝔸) C) (ha : Natural (𝔸 := 𝔸) A)
    (tc : Pool.Fill.Has M sem ty ∅ (filling C)) (ta : Pool.Fill.Has M sem ty ∅ (filling A)) :
    Pool.Fill.TRef M sem ty ∅ (filling C) (filling A) := by
  refine ⟨tc.1, ta.1, fun k x D p hs hx hp pre => ?_⟩
  let a : H.Act := ⟨k, x⟩
  have inc : supp (𝔸 := 𝔸) a ⊆ D := by rw [ActSig.supp_act]; exact hx
  exact TRef.thrF he hi hw hp (supports_mono inc (natural_support hc a))
    (supports_mono inc (natural_support ha a)) (tc.2 k x D p hs hx hp pre)
    (ta.2 k x D p hs hx hp pre) (r k x D p hx hp pre).refNom

end Proofs

end SSA.ConcurrentMorphisms
