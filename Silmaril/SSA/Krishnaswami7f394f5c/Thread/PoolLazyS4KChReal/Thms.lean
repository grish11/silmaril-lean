module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChReal.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI4.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveHypA.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChReal

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KChReal
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (IsTake)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 X']

theorem ChRel.lkIns_held {π : FinPerm 𝔸} {T T₂ : Tbl 𝔸 W Fml} (h : ChRel π T T₂) (ℓ : 𝔸)
    (R R' : Fml) : ChRel π (T.lkIns ℓ (R, .held)) (T₂.lkIns (π ℓ) (R', .held)) :=
  ChRel.proof_lkIns_held h ℓ R R'

theorem ChRel.lkDel {π : FinPerm 𝔸} {T T₂ : Tbl 𝔸 W Fml} (h : ChRel π T T₂) (ℓ : 𝔸) :
    ChRel π (T.lkDel ℓ) (T₂.lkDel (π ℓ)) :=
  ChRel.proof_lkDel h ℓ

theorem ChRel.thDel {π : FinPerm 𝔸} {T T₂ : Tbl 𝔸 W Fml} (h : ChRel π T T₂) (a : 𝔸) :
    ChRel π (T.thDel a) (T₂.thDel (π a)) :=
  ChRel.proof_thDel h a

theorem chRel_take (π : FinPerm 𝔸) {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) (σ₂ : Cfg 𝔸 S W Fml X')
    (hR : ChRel π σ.toTbl σ₂.toTbl) :
    ∃ (σ₃ : Cfg 𝔸 S W Fml X') (l' : MvLbl 𝔸 W Fml X'), IsTake l' ∧
      Move sem σ₂ (π • g) l' σ₃ (π • g₁) ∧ ChRel π σ₁.toTbl σ₃.toTbl :=
  proof_chRel_take π hl hm σ₂ hR

theorem chRel_chain (π : FinPerm 𝔸) {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') :
    ∀ (σ₂ : Cfg 𝔸 S W Fml X'), ChRel π σ.toTbl σ₂.toTbl →
      ∃ σ₂' : Cfg 𝔸 S W Fml X', RawChain sem σ₂ (π • g) σ₂' (π • g') :=
  proof_chRel_chain π h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E₀.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}

omit [Infinite 𝔸] in
theorem chr_val_of_smul {β : Type u} [MulAction (FinPerm 𝔸) β] {π : FinPerm 𝔸} {m : FMap 𝔸 β}
    {n : 𝔸} {b : β} (h : (π • m).val n = some b) : m.val (π⁻¹ n) = some (π⁻¹ • b) :=
  proof_chr_val_of_smul h

theorem chr_key_fix (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l)
    (hI : BackInv (Q := E₀.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
      ((Env.liberal M sem E₀ F).part x.env) (E₀.part x.env.env))
    {k : 𝔸} (hk : k ∈ x.pool.lk.dom ∪ x.pool.th.dom) : bdPerm pre k = k :=
  proof_chr_key_fix hat hI hk

theorem fwdW_chRel (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l)
    (hI : BackInv (Q := E₀.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
      ((Env.liberal M sem E₀ F).part x.env) (E₀.part x.env.env)) :
    ChRel θ⁻¹ l.2.1.toTbl r.2.1.toTbl :=
  proof_fwdW_chRel hat hI

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

theorem s4ChRealOk {own : W → Finset 𝔸} : S4ChRealOk (Y := Y) M sem own :=
  proof_s4ChRealOk

end

end SSA.V7f394f5c.SC.Pool
