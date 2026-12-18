module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KDebts.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KNoStop.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCopyEnv
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal)
open _root_.SSA.V2a3fbcd1.SC.Pool (bdPerm)
open _root_.SSA.V76b54c82.SC.Pool (mh_bsEnv_node mh_eact_lk_cases mh_move_cases)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_copyEnvOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (G : Finset 𝔸) (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
    (F : E.Q → Prop) (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) :
    CopyEnvOk M sem E own G Rs F τz d := by
  intro θ pre gh x D σr σr' q q' B N lb l₀ acc l hat hne hMv _hfit' hl hbs
  rcases mh_move_cases hMv with ⟨rfl, rfl⟩ | ⟨lab, T', rfl, rfl, hE⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  · cases hl
    obtain ⟨T₀, T₀', hE₀⟩ := mh_bsEnv_node hbs
    have hlibcell : ∀ n, n ∈ ((Env.liberal M sem E F).part q.2.2).2.2.1.dom →
        θ n ∈ ((Env.liberal M sem E F).part x.env).2.2.1.dom :=
      fun n h => mh_lib_cell (r := (D, σr, q)) hat h
    refine ⟨fun ℓ hℓ hfree => ?_, fun a ha =>
      absurd (hat.thPriv (Finset.mem_sdiff.1 ha).1) (Finset.mem_sdiff.1 ha).2⟩
    obtain ⟨hℓd, -⟩ := Finset.mem_sdiff.1 hℓ
    obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hℓd
    obtain ⟨e', he', hfe'⟩ := mh_real_free (r := (D, σr, q)) hat he (hfree e he)
    have hθn : θ (θ⁻¹ (bdPerm pre ℓ)) = bdPerm pre ℓ := FinPerm.apply_inv_self θ _
    rw [← hθn, Cfg.smul_toTbl, Cfg.smul_toTbl, Tbl.smul_lk, Tbl.smul_lk, FMap.smul_val_apply,
      FMap.smul_val_apply]
    rcases mh_eact_lk_cases hE (θ⁻¹ (bdPerm pre ℓ)) with h | h | ⟨R, h⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact congrArg _ h
    · exact absurd (h.symm.trans he') (by simp)
    · obtain rfl := Option.some.inj (h.symm.trans he')
      exact absurd hfe' (by simp [LockE.isHeld])
    · have hn := hlibcell _ (mh_eact_acquire hE₀).1
      rw [hθn] at hn
      exact absurd hn (mh_noExp_lib hat hne hℓ hfree)
    · have hn := hlibcell _ (mh_eact_destroy hE₀).1
      rw [hθn] at hn
      exact absurd hn (mh_noExp_lib hat hne hℓ hfree)
  · exact (LRel.not_cont hl).elim

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4RdNoStopOk : S4RdNoStopOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls r hF p hpL κ p₀ hq
  obtain ⟨ρ, B, gB, hsp, -, -, -, hr2⟩ := (hF.i1 p hpL).real
  have hρ : ρ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p₀) := by
    rw [hr2] at hq
    exact hq
  have hR := hF.rounds.rounds p.1 (List.mem_map_of_mem hpL)
  have hu : u.2.1.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p₀) :=
    frel_rest_thr hR.rel (hsp.pool.left hρ)
  rcases hF.colours.cover t (FMap.mem_dom_of_eq_some hu) with ⟨e, he, ht⟩ | ⟨-, y, p', hy⟩
  · have hRe := hF.rounds.rounds e he
    obtain ⟨⟨c₀, p₁⟩, hc₀⟩ := FMap.mem_dom_iff.1 ht
    have hu' := frel_pool_thr hRe.rel hc₀
    rw [hu] at hu'
    obtain ⟨hb, rfl⟩ := Prod.mk.inj (Option.some.inj hu')
    rcases Tree.cases c₀ with rfl | ⟨z, rfl⟩ | ⟨a, κ₀, rfl⟩
    · rw [Tree.bot_bind] at hb
      exact Tree.bot_ne_node _ _ hb.symm
    · rcases z with y | x'
      · rw [Tree.ret_bind] at hb
        exact Tree.ret_ne_node _ _ _ hb.symm
      · rw [Tree.go_inr] at hb
        obtain ⟨hut, -, hmid, hsup⟩ := hRe.ret hF.rounds.known hc₀
        obtain ⟨x'', κ₀, hsil, hcx⟩ := dagger_stop hb.symm
        exact noStop_silent H.unif (hF.sdG.trans hF.rounds.base) hF.rounds.known
          hF.rounds.sound hsil hcx hut hsup hmid
    · rw [Tree.bind_node] at hb
      have ha := Tree.node_act_inj hb
      subst ha
      exact hRe.valid.here.2.stop κ₀ p₀ hc₀
  · rw [hu] at hy
    exact Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj hy)).1.symm

end

end SSA.V7f394f5c.SC.Pool
