module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMergeA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem proof_mergeStepOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (Y Z : Type u)
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] : MergeStepOk M sem Y Z := by
  intro _ E₀ _ d F₀ u v r' D hR _ hvD hst hout
  obtain ⟨Du, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₀⟩ := v
  obtain ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ := hR
  cases hJ with
  | mk hsp hside hfit hsub hids =>
  cases hst with
  | @mk _ _ σ₁' _ s B N z hF₁ hs₁ hd =>
  simp only at hout hvD hDD hsubD hpids hG
  change FitsAt sem σ₁ g₁ z at hF₁
  change Step M sem σ₁ g₁ s B N σ₁' at hs₁

  have hnr : ∀ c p, σ₁.pool.val s = some (c, p) → ∀ y, c ≠ Tree.ret y := by
    rintro c p hc y rfl
    obtain ⟨-, rfl⟩ := (SSA.SC.Pool.Step.eq_ret hs₁) hc
    have : (((σ₁.dropThr s).putOut s y p).out.val s) = some (y, p) := by
      simp [Cfg.putOut]
    rw [hout] at this
    simp [FMap.empty] at this
  obtain ⟨ρ₁', hsρ, hP'⟩ := hs₁.rel hP (fun c c' p hc hc' hcb => by
    obtain ⟨c'', hc'', hcc⟩ := hP.thr hc
    obtain rfl := (Prod.mk.inj (Option.some.inj (hc''.symm.trans hc'))).1
    rw [show c'' = Tree.bind c d from hcc]
    exact head_cont d hcb (hnr c p hc))
  obtain ⟨zu, hFu⟩ := hfit
  have hFρ : FitsAt sem ρ₁ g₁ zu := hsp.fitsAt_left hside hFu
  have ez : zu = z := (hP.fitsAt_iff.1 hFρ).unique hF₁
  rw [ez] at hFu
  have hB₂ : Disjoint B (σ₂.pool.dom ∪ σ₂.out.dom) :=
    hd.mono_right (hids.trans (hvD.trans Finset.subset_union_left))
  obtain ⟨σ', hs, hsp'⟩ := hsρ.merge_left hsp hside hFu hB₂
  have hdu : Disjoint B (Du ∪ supp z.1) :=
    hd.mono_right (Finset.union_subset_union_left (hDD.trans hvD))
  have hd₁ : Disjoint B (D₁ ∪ supp z.1) := hd.mono_right (Finset.union_subset_union_left hvD)
  have hstep : (sys M sem E₀).step (Du, σ, q) (Du ∪ N ∪ supp z.1, σ', q) :=
    EStep.mk hFu hs hdu
  have hD₁ : D₁ ⊆ Du ∪ supp z.1 := hsubD z hFu
  refine ⟨(Du ∪ N ∪ supp z.1, σ', q), (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂, g₁, q)), hstep,
    EStep.mk (part := (E₀.resume M sem d F₀).part) hF₁ hs₁ hd₁,
    ⟨ρ₁', hP', JRel.mk hsp' hside (hs.fits ⟨z, hFu⟩) (Finset.Subset.refl _)
      (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
      Finset.union_subset_union_left (Finset.union_subset_union_left hDD), ?_, hG.step hstep, ?_⟩,
    Finset.union_subset_union_left (Finset.union_subset_union_left hvD), rfl⟩
  · intro z₁ _ a ha
    have := @hD₁ a
    simp only [Finset.mem_union] at ha this ⊢
    tauto
  · exact hs₁.ids.trans ((Finset.union_subset_union_left hpids).trans Finset.subset_union_left)

end

end SSA.V76b54c82.SC.Pool
