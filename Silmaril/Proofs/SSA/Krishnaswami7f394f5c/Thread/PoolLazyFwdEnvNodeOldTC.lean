module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOldC.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOldTB.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldTC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (fonIsTake fotIsAcq fotIsDes fotIsJoin)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

theorem proof_fonLblOk_mono {P₁ P₂ : SSA.Pool.Lbl 𝔸 W Fml → Prop} (h : FonLblOk P₁ M sem E own G Rs F τz d Jr)
    (hP : ∀ l, P₂ l → P₁ l) : FonLblOk P₂ M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hl
  exact h H θ pre gh x D σr σr' q q' B N lab z Dl σl acc (hP lab hl)

theorem proof_fonTakeOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FonTakeOk M sem E own G Rs F τz d Jr :=
  proof_fonLblOk_mono (fonLblOk_or (fonLblOk_or (fotAcquire E own G Rs F τz d Jr)
    (fotDestroy E own G Rs F τz d Jr)) (fotJoin E own G Rs F τz d Jr)) fun l hl => by
    cases l <;> (delta fonIsTake at *; delta fotIsDes at *; delta fotIsJoin at *; delta fotIsAcq at *; simp_all)

end

end SSA.V7f394f5c.SC.Pool
