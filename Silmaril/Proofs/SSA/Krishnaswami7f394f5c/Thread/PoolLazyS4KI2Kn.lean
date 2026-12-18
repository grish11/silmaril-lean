module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2Begin.Thms
public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI2Kn
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Step.eq_ret)
open _root_.SSA.V4e6bef02.SC.Pool (supports_opt_of_val)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_i2k_stage_out {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {p : RdL M sem E G F c τ Jr}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) (hLs : Ls = [p])
    {zz : Y ⊕ A} {pp : Part 𝔸 W Fml} (hout : r.2.1.out.val t = some (zz, pp)) :
    p.1.2.2.1.pool.val t = some (Tree.ret zz, pp) ∧
      r.2.1.tok.val t = p.1.2.2.1.tok.val t := by
  subst hLs
  obtain ⟨p₀, hp₀, v, hv, -, hrv⟩ := hFr.head
  have e₀ : p = p₀ := Option.some.inj hp₀
  cases e₀
  have hRA := hFr.rounds.rounds p.1 (List.mem_map_of_mem (List.mem_singleton_self _))
  obtain ⟨ρ₁, hP, -⟩ := hRA.rel
  have hoe : p.1.2.2.1.out.dom = ∅ := hP.out_empty
  have hσr : r.2.1 = v.2.1 := congrArg Prod.fst hrv
  rw [hσr] at hout ⊢
  rcases hv with hv | ⟨-, -, hst⟩
  · exfalso
    subst hv
    have hm : t ∈ p.1.2.2.1.out.dom := FMap.mem_dom_of_eq_some hout
    rw [hoe] at hm
    exact Finset.notMem_empty _ hm
  · generalize hw : p.1.2 = w at hst hoe ⊢
    cases hst with
    | @mk D₀ σ₀ σ₁ q₀ s₀ B₀ N₀ z₀ hF₀ hs₀ hd₀ =>
      simp only at hoe hout ⊢
      have hno : σ₀.out.val t = some (zz, pp) → False := fun h1 => by
        have hm : t ∈ σ₀.out.dom := FMap.mem_dom_of_eq_some h1
        rw [hoe] at hm
        exact Finset.notMem_empty _ hm
      by_cases hr0 : ∃ (x' : Y ⊕ A) (p' : Part 𝔸 W Fml),
          σ₀.pool.val s₀ = some (Tree.ret x', p')
      · obtain ⟨x', p', hx⟩ := hr0
        obtain ⟨-, rfl⟩ := Step.eq_ret hs₀ hx
        by_cases hss : s₀ = t
        · subst hss
          have e : some (x', p') = some (zz, pp) := by
            rw [← hout]; simp [Cfg.putOut]
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
          exact ⟨hx, rfl⟩
        · exfalso
          refine hno ?_
          rw [← hout]
          simp [Cfg.putOut, Cfg.dropThr, FMap.val_insert_of_ne _ (Ne.symm hss)]
      · exfalso
        have e := Step.out_eq hs₀ (fun x' p' h => hr0 ⟨x', p', h⟩)
        rw [e] at hout
        exact hno hout

theorem proof_i2StageKnOk : I2StageKnOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx b hb
  have H := ctx.hyp
  have hW : NomSepAlg.W1 𝔸 W := H.fwd.back.w1
  have hFr := ctx.inv.toS4Fr
  obtain ⟨-, p, -, hLs1, -⟩ := ctx.el
  rcases ctx.st with ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, -, -, -, hMv, -, -, hKd, -, -, -, hag,
        hrec⟩
  · cases h
  · rcases h with h | ⟨_, h⟩ <;> cases h
  obtain ⟨zz, pp, o, rfl⟩ := hKd
  obtain ⟨hout, rfl, -, -⟩ := Move.cont_inv hMv
  have hσ : r.2.1 = σr := by rw [hr]
  rw [← hσ] at hout
  obtain ⟨hpool, htok⟩ := proof_i2k_stage_out hFr hLs1 hout
  have hne : r.2.1.out ≠ FMap.empty := fun he => by
    rw [he] at hout
    cases hout

  rcases hrec.link b hb with hold | ⟨-, hbl, hbr⟩
  · exact (i2b_pre_nil_of_out ctx.fwd.toFwdAtW hne b hold).elim
  obtain ⟨hbD, hbn⟩ := Finset.mem_inter.1 hbr
  have e : θ' (θ⁻¹ b.2) = b.2 := by
    rw [hag _ hbD (by rw [FinPerm.apply_inv_self]; exact hbl), FinPerm.apply_inv_self]
  have hn' : θ'⁻¹ b.2 = θ⁻¹ b.2 := by
    have h := FinPerm.inv_apply_self θ' (θ⁻¹ b.2)
    rwa [e] at h
  rw [hn']

  have hpL : p ∈ Ls := by rw [hLs1]; exact List.mem_singleton_self _
  have hRA := hFr.rounds.rounds p.1 (List.mem_map_of_mem hpL)
  have hv : p.1.2.1 ⊆ u.1 := frel_known_sub hRA.rel hFr.rounds.known
  have hsp : Supports (↑p.1.2.1 : Set 𝔸) p.1.2.2.1 := (hRA.known hW).pool
  have hspool : Supports (↑p.1.2.1 : Set 𝔸) p.1.2.2.1.pool := fun ψ hψ => by
    rw [← Cfg.smul_pool, hsp ψ hψ]
  have hstok : Supports (↑p.1.2.1 : Set 𝔸) p.1.2.2.1.tok := fun ψ hψ => by
    rw [← Cfg.smul_tok, hsp ψ hψ]
  have hval := FMap.supports_val hspool hpool
  have hzz : Supports (↑p.1.2.1 : Set 𝔸) zz := fun ψ hψ => by
    have h1 := congrArg Prod.fst (hval ψ hψ)
    simp only [Prod.smul_fst, Tree.smul_ret] at h1
    exact Tree.ret_inj h1
  have hpp : Supports (↑p.1.2.1 : Set 𝔸) pp := fun ψ hψ => congrArg Prod.snd (hval ψ hψ)
  have ho : Supports (↑p.1.2.1 : Set 𝔸) (r.2.1.tok.val t) := by
    rw [htok]; exact supports_opt_of_val hstok
  have ht : t ∈ p.1.2.1 :=
    FMap.dom_subset_of_supports hspool (FMap.mem_dom_of_eq_some hpool)
  apply hv
  rw [← hσ] at hbn
  simp only [MvLbl.names, Finset.mem_union, Finset.mem_singleton] at hbn
  rcases hbn with h | h | h | h
  · rw [h]; exact ht
  · exact supp_subset hzz h
  · exact supp_subset hpp h
  · exact supp_subset ho h

end

end SSA.V7f394f5c.SC.Pool
