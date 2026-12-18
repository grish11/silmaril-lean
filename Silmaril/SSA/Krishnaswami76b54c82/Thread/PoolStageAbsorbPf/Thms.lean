module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageAbsorb.Thms
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageAbsorbPf

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageAbsorbPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Vb0560279.SC.Pool (Cfg.idle)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem abs_split_idle {X : Type u} {σ ρ : Cfg 𝔸 S W Fml X} (h : Split σ ρ Cfg.idle) : σ = ρ :=
  proof_abs_split_idle h

theorem abs_mix_shift {β : Type u} {m m₁ m₂ m₁' m₂' : FMap 𝔸 β} (h : Mix m m₁ m₂)
    (h' : ∀ a, (m₁'.val a = m₁.val a ∧ m₂'.val a = m₂.val a) ∨
      (m₁'.val a = none ∧ m₂'.val a = (m₂.val a).orElse fun _ => m₁.val a)) :
    Mix m m₁' m₂' :=
  proof_abs_mix_shift h h'

theorem abs_one_eq {X : Type u} (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    (((Cfg.idle : Cfg 𝔸 S W Fml X).setThr t c p).putTok t o).withTbl T = Cfg.one T t c p o :=
  proof_abs_one_eq T t c p o

theorem abs_supports_one {X : Type u} [Nominal 𝔸 X] {s₀ : Finset 𝔸} {ρ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : Supports (↑s₀ : Set 𝔸) ρ)
    (ht : ρ.pool.val t = some (c, p)) :
    Supports (↑s₀ : Set 𝔸) (Cfg.one ρ.toTbl t c p (ρ.tok.val t)) :=
  proof_abs_supports_one h ht

theorem absorbOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    AbsorbOk M sem J₀ J' sd c c' τ :=
  proof_absorbOk

end

end SSA.V76b54c82.SC.Pool
