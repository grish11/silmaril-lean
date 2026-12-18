module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdOut.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdOut
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (fwo_chain_kept fwo_chain_le fwo_move fwo_move_le fwo_round_card)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwd_out_kept {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l s l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAt M sem E own G Rs F τz d θ' pre' gh' x' r' l')
    (hmv : (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s)
    (hrest : Relation.ReflTransGen
      (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l')
    (hout : r'.2.1.out = r.2.1.out) :
    s.2.1.out = l.2.1.out ∧
      Relation.ReflTransGen
        (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
          b.2.1.out = a.2.1.out) s l' := by
  have hl := fwo_round_card hat.round
  have hl' := fwo_round_card hat'.round
  rw [hout] at hl'
  have h1 := fwo_chain_le hrest
  have h2 := fwo_move_le hmv
  rcases fwo_move hmv with e | e
  · exact ⟨e, fwo_chain_kept hrest (by omega)⟩
  · omega

end

end SSA.V7f394f5c.SC.Pool
