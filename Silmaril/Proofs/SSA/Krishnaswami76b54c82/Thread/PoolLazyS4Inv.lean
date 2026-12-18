module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdStart.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4Inv.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4Inv
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.Named.liberal Env.liberal)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.tight_move)
open _root_.SSA.Vcf4d4394.SC.Pool (resLeast roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem FwdHyp.proof_round {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) :
    FwdHyp M sem (Env.roundEnv M sem E F) own G (resLeast G τz d Jr) (roundF M sem E F)
      τz d Jr := by
  have hb := H.back
  have hNl : (Env.liberal M sem E F).Named G :=
    Env.Named.liberal hb.w1 hb.pers hb.equiv hb.noInv hb.semEq hb.named H.fEq
  have hNb : ((Env.liberal M sem E F).beside M sem fun x => F x.env).Named G :=
    Env.Named.beside hb.w1 hb.pers hb.equiv hb.noInv hb.semEq hNl
      (fun π hπ q hq => H.fEq π hπ _ hq)
  refine ⟨⟨hb.w1, hb.pers, hb.loc, hb.noInv, hb.equiv, hb.semEq, hb.valSwap, hb.ownEq,
    hb.ownSupp, hb.ownSub, hb.ownJoin, hb.ownAct, hb.tokNamed, hb.tokSame, SSA.Vc314fd3e.SC.Pool.Env.Named.tight hNb⟩,
    fun q B N l acc q' h => Env.tight_move h, fun π hπ q hq => H.fEq π hπ _ hq, H.tEq, H.dEq,
    H.jEq, fun z p π hJ hπ => ⟨z, π, hJ, rfl, hπ, rfl⟩⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_fwdRunOk_of {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hK : S4KeepOk M sem E own G Rs F Jr J J' sd c c' τ) :
    FwdRunOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H hPE hGC hS3 hU hprem hJr
  obtain ⟨hinit, hstep, hmove⟩ := hK H hPE hGC hS3 hU hprem hJr
  refine ⟨fun θ pre gh x r l =>
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l ∧
      S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x r l, fun _ _ _ _ _ _ h => h.1, ?_, ?_, ?_⟩
  · intro D σr σ g o sn hR htbl hP hKl hlib htk hgf hkf hsf hfs hfit hgp hKr hSt
    exact ⟨fwdStartOk E own G Rs F (Sum.map id τ) (Tree.go c) D σr σ g o sn hR htbl hP hKl hlib
      htk hgf hkf hsf hfs hfit hgp hKr,
      hinit D σr σ g o sn hR htbl hP hKl hlib htk hgf hkf hsf hfs hfit hgp hKr hSt⟩
  · intro θ pre gh x r r' l hR hs hsafe hout
    obtain ⟨hck, hkeep⟩ := hstep θ pre gh x r r' l hR.1 hR.2 hs hsafe hout
    obtain ⟨θ', gh', l', hl, hq, hθ, hat'⟩ :=
      (hS3 E G Rs F Jr).1 H θ pre gh x r r' l hR.1 hs hck hsafe hout
    exact ⟨θ', gh', l', hl, hq, hθ, hat', hkeep θ' gh' l' hl hq hθ hat'⟩
  · intro θ pre gh x r r' l acc hR hm hJ ho hkp ho'
    cases hm with
    | @mk D σr σr' q q' B N lb z hF hmE hmv hfit' hd =>
      obtain ⟨h1, h2, h3, hkeep⟩ := hmove θ pre gh x D σr σr' q q' B N lb z l acc hR.1 hR.2 hF
        hmE hmv hfit' hd hJ ho hkp ho'
      obtain ⟨θ', pre', gh', x', s, l', hl, hrt, hθ, hat', hlk⟩ :=
        (hS3 E G Rs F Jr).2 H θ pre gh x D σr σr' q q' B N lb z l acc hR.1 hF hmE hmv hfit' hd
          h1 h2 h3 hJ ho hkp ho'
      exact ⟨θ', pre', gh', x', s, l', hl, hrt, hθ, hat',
        hkeep θ' pre' gh' x' s l' hl hrt hθ hlk hat'⟩

end

end SSA.V76b54c82.SC.Pool
