module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KDebts.Thms
public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KSafe
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V2a3fbcd1.SC.Pool (SafeActs)
open _root_.SSA.Vc314fd3e.SC.Pool (RoundPool)
open _root_.SSA.Veacde6ef.SC.Pool (OkAt.safeActs)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_safeActs_roundPool {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Z : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
    {M : Machine 𝔸 S W}
    (hE : M.Equivariant) {τz : Zr → Z} {θ : FinPerm 𝔸}
    {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z} (hR : RoundPool τz (θ • σr) σ)
    (hs : SafeActs M σr) : SafeActs M σ := by
  intro t k v κ p ht
  rw [hR.pool t] at ht
  obtain ⟨⟨tr, p₀⟩, he, hl⟩ := Option.map_eq_some_iff.1 ht
  rw [Cfg.smul_pool, FMap.smul_val] at he
  obtain ⟨⟨tr₀, p₁⟩, he₀, hpr⟩ := Option.map_eq_some_iff.1 he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (θ • tr₀, θ • p₁) = (tr, p₀) from hpr)
  obtain ⟨hb, rfl⟩ := Prod.mk.inj hl
  rcases Tree.cases tr₀ with rfl | ⟨z, rfl⟩ | ⟨⟨k', v'⟩, κ₀, rfl⟩
  · change Tree.bind (θ • (⊥ : Tree (thrSigF 𝔸 Fml S).R Zr)) _ = _ at hb
    rw [Tree.smul_bot, Tree.bot_bind] at hb
    exact fun _ => Tree.bot_ne_node _ _ hb
  · change Tree.bind (θ • Tree.ret z) _ = _ at hb
    rw [Tree.smul_ret, Tree.ret_bind] at hb
    exact fun _ => Tree.ret_ne_node _ _ _ hb
  · change Tree.bind (θ • Tree.node _ κ₀) _ = _ at hb
    rw [Tree.smul_node_mk, Tree.bind_node] at hb
    have ha := Tree.node_act_inj hb
    obtain ⟨rfl, hv⟩ := ActSig.Act.mk.inj ha
    have hv' : θ • (show S.Arg k from v') = v := eq_of_heq hv
    subst hv'
    have hsafe := hs _ k v' κ₀ p₁ he₀
    intro hn
    have hq := hE θ ⟨k, (show S.Arg k from v')⟩ p₁.1
    rw [Option.map_eq_none_iff.1 (hq.symm.trans hn)] at hsafe
    exact hsafe rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4SafeOk : S4SafeOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls r hFr p hp
  have hR := hFr.rounds.rounds p.1 (List.mem_map_of_mem hp)
  have hs : SafeActs M p.1.2.2.1 := OkAt.safeActs hR.valid.here.2
  have hO := hFr.i1 p hp
  obtain ⟨ρ, B, gB, -, -, -, hpool, -⟩ := hO.real
  rw [← hpool] at hs
  exact proof_safeActs_roundPool H.unif.hE hO.fwd.round hs

end

end SSA.V7f394f5c.SC.Pool
