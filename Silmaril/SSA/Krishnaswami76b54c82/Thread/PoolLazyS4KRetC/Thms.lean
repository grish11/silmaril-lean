module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetC

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRetC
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

theorem resume_move_cont_shape {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
    {Y Z : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E₀ : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F₀ : E₀.Q → Prop} {t : 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {q : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q}
    {acc : Bool} {r : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (hdom : σ.out.dom = {t})
    (h : (sys M sem (E₀.resume M sem d F₀)).move (D, σ, q) acc r)
    (hr : r.2.1.out = FMap.empty) :
    ∃ (x : Z) (p g₁' : Part 𝔸 W Fml),
      σ.out.val t = some (x, p) ∧
      BigJoin (((q.1.setThr t (d x) p).putTok t (σ.tok.val t)).part (E₀.part q.2.2))
        ((q.1.setThr t (d x) p).putTok t (σ.tok.val t)).slots g₁' ∧
      r.2 = ((σ.dropOut t).dropTok t, (q.1.setThr t (d x) p).putTok t (σ.tok.val t), g₁', q.2.2) :=
  proof_resume_move_cont_shape hdom h hr

theorem contDetOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (Y Z : Type u)
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] : ContDetOk M sem Y Z :=
  proof_contDetOk M sem Y Z

end

end SSA.V76b54c82.SC.Pool
