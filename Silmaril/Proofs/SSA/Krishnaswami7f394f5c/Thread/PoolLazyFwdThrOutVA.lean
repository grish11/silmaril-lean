module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrBaseA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrOutVA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem FwdAtW.proof_mono_names {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r (D, σ, q)) (hD : D ⊆ D')
    (hρ : r.2.2.1.pool ≠ FMap.empty) :
    FwdAtW M sem E own G Rs F τz d θ pre gh x r (D', σ, q) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h.names
  refine { h with
    names := ⟨s, h1, h2, h3, fun a ha => hD (h4 a ha)⟩
    phase := ?_
    knownL := h.knownL.mono hD }
  rcases h.phase with ⟨h0, -⟩ | ⟨ha, hb, hI⟩
  · exact absurd h0 hρ
  · exact Or.inr ⟨ha, hb, { hI with pcD := hI.pcD.trans hD }⟩

end

end SSA.V7f394f5c.SC.Pool
