module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpq.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KOpqA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.start stripTok_empty)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_bstep_split_left {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
    {σ₂ ρ B σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {Bn N : Finset 𝔸}
    {l₀ : MvLbl 𝔸 W Fml Y} (hsp : Split σ₂ ρ B) (hs : s ∈ ρ.pool.dom)
    (hst : BStep M sem σ₂ s Bn N l₀ σ₂') (hout : B.out.val s = none)
    (htok : ∀ a ∈ Bn, B.tok.val a = none) :
    ∃ ρ', Split σ₂' ρ' B ∧ BStep M sem ρ s Bn N l₀ ρ' := by
  obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hs
  have hσ : σ₂.pool.val s = some e := hsp.pool.left he
  have hn₂ : B.pool.val s = none := hsp.pool.right_none he
  have hk₂ : B.tok.val s = none := hsp.tokR s (Finset.mem_union_left _ hs)
  cases hst with
  | base hs₂ hnf hj hact hj' hd hsub =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    exact ⟨_, hsp.setThr_left hn₂ hk₂ _ _, .base he hnf hj hact hj' hd hsub⟩
  | @fork P Q κ p pc pp pp' a T₀ T₀' hs₂ hpr hpc hj hap hao hact =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    have hka : B.tok.val a = none := htok a (Finset.mem_singleton_self a)
    have hpa : B.pool.val a = none :=
      FMap.not_mem_dom_iff.1 fun hm => hap (hsp.pool_sub_right hm)
    have hoa : B.out.val a = none :=
      FMap.not_mem_dom_iff.1 fun hm => hao (hsp.out_sub_right hm)
    refine ⟨_, ((hsp.setThr_left hpa hka _ pc).setThr_left hn₂ hk₂ _ pp').setTok_left hpa hoa hka Q,
      .fork he hpr hpc hj (fun hm => hap (hsp.pool_sub_left hm))
        (fun hm => hao (hsp.out_sub_left hm)) hact⟩
  | stop hs₂ hk hp =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    rw [← hsp.tok_left hs] at hk
    exact ⟨_, (hsp.dropThr_left hn₂).dropTok_left hk₂, .stop he hk hp⟩
  | stopRest hs₂ hk hp hr =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    rw [← hsp.tok_left hs] at hk
    obtain ⟨pr₁, hpr₁, hj⟩ := join_assoc' hr hsp.rest
    exact ⟨_, ((hsp.dropThr_left hn₂).setRest_left hj).dropTok_left hk₂,
      .stopRest he hk hp hpr₁⟩
  | ret hs₂ =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    exact ⟨_, (hsp.dropThr_left hn₂).putOut_left hout hk₂ _ _, .ret he⟩
  | node hs₂ hn hact =>
    obtain rfl := Option.some.inj (hσ.symm.trans hs₂)
    exact ⟨_, hsp.setThr_left hn₂ hk₂ _ _, .node he hn hact⟩

theorem proof_roundEnv_liberal_part_start (F : E.Q → Prop) (gB : Part 𝔸 W Fml) (B : Cfg 𝔸 S W Fml Y)
    (o : LibSt 𝔸 S W Fml Y E.Q) :
    (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part
      (LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)) = gB :=
  stripTok_empty gB

theorem proof_opqThrOk' (F : E.Q → Prop) (σ₂ ρ B σ₂' : Cfg 𝔸 S W Fml Y) (gB g₁ g₁' : Part 𝔸 W Fml)
    (o : LibSt 𝔸 S W Fml Y E.Q) (s : 𝔸) (Bn N : Finset 𝔸) (l₀ : MvLbl 𝔸 W Fml Y)
    (hsp : Split σ₂ ρ B) (hbj : BigJoin (B.part ((Env.liberal M sem E F).part o)) B.slots gB)
    (hg₁ : BigJoin (σ₂.part ((Env.liberal M sem E F).part o)) σ₂.slots g₁)
    (hs : s ∈ ρ.pool.dom) (hst : BStep M sem σ₂ s Bn N l₀ σ₂')
    (hg₁' : BigJoin (σ₂'.part ((Env.liberal M sem E F).part o)) σ₂'.slots g₁')
    (hpo : Disjoint σ₂.pool.dom σ₂.out.dom) (hBn : Disjoint Bn g₁.2.2.2.dom) :
    ∃ ρ' : Cfg 𝔸 S W Fml Y, Split σ₂' ρ' B ∧ BStep M sem ρ s Bn N l₀ ρ' ∧
      BigJoin (ρ'.part ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part
        (LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)))) ρ'.slots g₁' := by
  have hout : B.out.val s = none := FMap.not_mem_dom_iff.1 fun hm =>
    Finset.disjoint_left.1 hpo (hsp.pool_sub_left hs) (hsp.out_sub_right hm)
  have htok : ∀ a ∈ Bn, B.tok.val a = none := fun a ha =>
    hsp.tok_right_none hg₁ (Finset.disjoint_left.1 hBn ha)
  obtain ⟨ρ', hsp', hst'⟩ := proof_bstep_split_left hsp hs hst hout htok
  refine ⟨ρ', hsp', hst', ?_⟩
  rw [proof_roundEnv_liberal_part_start]
  exact (hsp'.prod_iff hbj).1 hg₁'

theorem proof_opqThrOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) : OpqThrOk M sem E F :=
  fun _ σ₂ ρ B σ₂' gB g₁ g₁' o s Bn N l₀ hsp hbj hg₁ hs hst hg₁' hpo hBn =>
    proof_opqThrOk' F σ₂ ρ B σ₂' gB g₁ g₁' o s Bn N l₀ hsp hbj hg₁ hs hst hg₁' hpo hBn

end

end SSA.V76b54c82.SC.Pool
