module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpq.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KOpqA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.start)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem bstep_split_left {σ₂ ρ B σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {Bn N : Finset 𝔸}
    {l₀ : MvLbl 𝔸 W Fml Y} (hsp : Split σ₂ ρ B) (hs : s ∈ ρ.pool.dom)
    (hst : BStep M sem σ₂ s Bn N l₀ σ₂') (hout : B.out.val s = none)
    (htok : ∀ a ∈ Bn, B.tok.val a = none) :
    ∃ ρ', Split σ₂' ρ' B ∧ BStep M sem ρ s Bn N l₀ ρ' :=
  proof_bstep_split_left hsp hs hst hout htok

theorem roundEnv_liberal_part_start (F : E.Q → Prop) (gB : Part 𝔸 W Fml) (B : Cfg 𝔸 S W Fml Y)
    (o : LibSt 𝔸 S W Fml Y E.Q) :
    (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part
      (LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)) = gB :=
  proof_roundEnv_liberal_part_start F gB B o

theorem opqThrOk' (F : E.Q → Prop) (σ₂ ρ B σ₂' : Cfg 𝔸 S W Fml Y) (gB g₁ g₁' : Part 𝔸 W Fml)
    (o : LibSt 𝔸 S W Fml Y E.Q) (s : 𝔸) (Bn N : Finset 𝔸) (l₀ : MvLbl 𝔸 W Fml Y)
    (hsp : Split σ₂ ρ B) (hbj : BigJoin (B.part ((Env.liberal M sem E F).part o)) B.slots gB)
    (hg₁ : BigJoin (σ₂.part ((Env.liberal M sem E F).part o)) σ₂.slots g₁)
    (hs : s ∈ ρ.pool.dom) (hst : BStep M sem σ₂ s Bn N l₀ σ₂')
    (hg₁' : BigJoin (σ₂'.part ((Env.liberal M sem E F).part o)) σ₂'.slots g₁')
    (hpo : Disjoint σ₂.pool.dom σ₂.out.dom) (hBn : Disjoint Bn g₁.2.2.2.dom) :
    ∃ ρ' : Cfg 𝔸 S W Fml Y, Split σ₂' ρ' B ∧ BStep M sem ρ s Bn N l₀ ρ' ∧
      BigJoin (ρ'.part ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part
        (LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q)))) ρ'.slots g₁' :=
  proof_opqThrOk' F σ₂ ρ B σ₂' gB g₁ g₁' o s Bn N l₀ hsp hbj hg₁ hs hst hg₁' hpo hBn

theorem opqThrOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) : OpqThrOk M sem E F :=
  proof_opqThrOk M sem E F

end

end SSA.V76b54c82.SC.Pool
