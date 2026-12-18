module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdW.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdW
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdMoveTo_of_W {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hFl : FwdFlushOk M sem E own G Rs F τz d Jr)
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop}
    {D : Finset 𝔸} {q : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr}
    {acc : Bool} {ek : Prop}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdMoveToW M sem E own G Rs F τz d θ pre x start D q B N lb acc ek r' l) :
    FwdMoveTo M sem E own G Rs F τz d θ pre x start D q B N lb acc ek r' l := by
  obtain ⟨θ', pre', gh', x', s, l', hmv, hst, hrt, hag, hat, hrec⟩ := h
  obtain ⟨x'', l'', hrt', hat', hpv, henv, hsn, -, hlk, hth⟩ := hFl H θ' pre' gh' x' r' l' hat
  have hV : x''.env.free ⊆ x'.env.free := by rw [henv]
  refine ⟨θ', pre', gh', x'', s, l'', hmv, hst.mono hV hsn, ?_, hag, hat', ?_⟩
  · refine Relation.ReflTransGen.trans ?_ hrt'
    exact Relation.ReflTransGen.mono (fun a b hab => ⟨hab.1, hab.2.mono hV hsn⟩) _ _ hrt
  · refine ⟨hrec.link, hpv ▸ hrec.priv, fun a ha => ?_, fun hk m e he => ?_,
      fun hk m e he => ?_⟩
    · rcases hrec.thr a ha with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hpv ▸ h))
      · exact Or.inr (Or.inr h)
    · exact hrec.ownLk hk m e (FMap.smul_val_sub (bdPerm pre') hlk m e he)
    · have e1 : (bdPerm pre' • x''.pool).th = (bdPerm pre' • x'.pool).th := by
        show bdPerm pre' • x''.pool.th = bdPerm pre' • x'.pool.th
        rw [hth]
      rw [e1] at he
      exact hrec.ownTh hk m e he

end

end SSA.V7f394f5c.SC.Pool
