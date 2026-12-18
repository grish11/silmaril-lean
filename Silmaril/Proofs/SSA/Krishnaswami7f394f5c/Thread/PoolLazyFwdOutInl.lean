module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdOutInl.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolStageFwd.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdOutInl
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (KeepsInr fwi_chain_keep fwi_chain_sub fwi_move fwi_move_sub
  fwo_round_dom)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_fwdContInlOk (τ : A → A') (d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y) :
    FwdContInlOk M sem τ d := by
  intro E _ own G Rs F θ θ' pre pre' gh gh' x x' r r' l s l' acc hat hat' hmr hθ hne hkr hmv hrest

  obtain ⟨t, ⟨z, p⟩, ht, hr'⟩ := (fwi_move hmr).resolve_left hne
  obtain ⟨y, rfl⟩ : ∃ y, z = Sum.inl y := by
    rcases z with y | a
    · exact ⟨y, rfl⟩
    · have := hkr t a p ht
      rw [hr', FMap.val_erase_self] at this
      exact absurd this (Option.some_ne_none _).symm

  have hl : l.2.1.out.val (θ t) = some (Sum.inl (θ • y), θ • p) := by
    rw [hat.round.out, Cfg.smul_out, FMap.smul_val, FinPerm.inv_apply_self, ht]
    simp [Sum.smul_inl]

  have hdom : ∀ k, k ≠ θ t → k ∈ l.2.1.out.dom → k ∈ l'.2.1.out.dom := by
    intro k hk hkl
    rw [fwo_round_dom hat.round, Cfg.smul_out, FMap.smul_dom] at hkl
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 hkl
    have ht₀r : t₀ ∈ r.1 :=
      Cfg.ids_subset hat.knownR.pool (Finset.mem_union_right _ ht₀)
    have hθl : θ t₀ ∈ l.1 := by
      refine Cfg.ids_subset hat.knownL.pool (Finset.mem_union_right _ ?_)
      rw [fwo_round_dom hat.round, Cfg.smul_out, FMap.smul_dom]
      exact Finset.mem_map_of_mem _ ht₀
    have hne₀ : t₀ ≠ t := fun e => hk (by rw [e]; rfl)
    rw [fwo_round_dom hat'.round, Cfg.smul_out, FMap.smul_dom, hr', FMap.dom_erase]
    have := Finset.mem_map_of_mem θ'.toEmbedding (Finset.mem_erase.2 ⟨hne₀, ht₀⟩)
    simpa [hθ t₀ ht₀r hθl] using this

  have hkeep : KeepsInr l.2.1 l'.2.1 := by
    intro k a q hv
    have hk : k ≠ θ t := by
      rintro rfl
      rw [hl] at hv
      cases hv
    obtain ⟨w, hw⟩ := FMap.mem_dom_iff.1 (hdom k hk (FMap.mem_dom_of_eq_some hv))
    have := fwi_move_sub hmv (fwi_chain_sub hrest hw)
    rw [hv] at this
    rw [hw, this]
  exact ⟨fun k a q hv => fwi_chain_sub hrest (hkeep k a q hv),
    fwi_chain_keep hrest fun k a q hv => hkeep k a q (fwi_move_sub hmv hv)⟩

end

end SSA.V7f394f5c.SC.Pool
