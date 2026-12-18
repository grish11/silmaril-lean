module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPool.Thms
import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Std/UnifStdSeg
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V7f394f5c.SC.Std

open _root_.SSA.RunOrder.SC.Std (poolEq)
open _root_.SSA.Designated.SC.Std (thr)
open _root_.SSA.Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_unif_std_seg : (poolEq 𝔸).Unif := by
  intro X Y Z _ _ _ Q₀ J₀ J₀' sc c c' τ hQ hJs hJ' hc hc' hτ hJJ _ hs hs' hle D x p hsc hx hm
  have hτx : Supports (↑D : Set 𝔸) (Tree.ret (τ x) : (thr 𝔸).Tr Z) :=
    SSA.Pool.supports_ret_image hτ hsc hx
  have hmono : ∀ {A : Type} [Nominal 𝔸 A] (K₀ : Set (A × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml))
      (D₁ D₂ : Finset 𝔸), D₁ ⊆ D₂ →
      sumPost (Machine.namesPost Q₀ D₁) (Machine.namesPost K₀ D₁) ⊆
        sumPost (Machine.namesPost Q₀ D₂) (Machine.namesPost K₀ D₂) :=
    fun K₀ _ _ h => monotone_sumPost (monotone_namesPost Q₀) (monotone_namesPost K₀) h
  -- the pools of the two loops are equal on runs
  have h := unif_std (𝔸 := 𝔸) hQ hJs hJ' hc hc' hτ (fun x p h _ => hJJ x p h) trivial
    (fun D x p h1 h2 h3 =>
      Machine.SafeDRev.validRuns (hmono J₀) (fun _ _ _ => subset_rfl) (hs D x p h1 h2 h3))
    (fun D z p h1 h2 h3 =>
      Machine.SafeDRev.validRuns (hmono J₀') (fun _ _ _ => subset_rfl) (hs' D z p h1 h2 h3))
    (fun D x p h1 h2 h3 =>
      ⟨Machine.SafeDRev.validRuns (hmono J₀') (fun _ _ _ => subset_rfl) (hle D x p h1 h2 h3).1,
        Machine.SafeDRev.validRuns (hmono J₀') (fun _ _ _ => subset_rfl) (hle D x p h1 h2 h3).2.1,
        (hle D x p h1 h2 h3).2.2⟩) hsc hx hm
  -- the two loops are safe thread by thread
  exact ⟨Machine.SafeDRev.dagger hc hs hsc hx hm,
    Machine.SafeDRev.dagger hc' hs' hsc hτx ⟨hJJ x p hm.1, hm.2⟩, h.2.2⟩

end SSA.V7f394f5c.SC.Std
