module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldC.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdBind.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOldB.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdEnvNodeOldC.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdFlush.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (fonIsDetach fonIsGive fonIsMade fonIsTake)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}

theorem proof_fonLblOk_or {P₁ P₂ : SSA.Pool.Lbl 𝔸 W Fml → Prop}
    (h₁ : FonLblOk P₁ M sem E own G Rs F τz d Jr) (h₂ : FonLblOk P₂ M sem E own G Rs F τz d Jr) :
    FonLblOk (fun l => P₁ l ∨ P₂ l) M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hP
  rcases hP with h | h
  · exact h₁ H θ pre gh x D σr σr' q q' B N lab z Dl σl acc h
  · exact h₂ H θ pre gh x D σr σr' q q' B N lab z Dl σl acc h

theorem proof_fonLblOk_made : FonLblOk fonIsMade M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lab z Dl σl acc hP hat hfit hm hq hlb
  have h := hlb.made_eq
  cases lab <;> (delta MvLbl.made at h; delta fonIsMade at hP; simp [Lbl.made] at hP h)

theorem proof_feoAfterNodeDetach (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeoAfterAt (fun l₀ => ∃ lab, l₀ = .node lab ∧ fonIsDetach lab) M sem E own G Rs F τz d Jr :=
  fon_after_of (fwdBindOk E own G Rs F τz d Jr) (fwdFlushOk E own G Rs F τz d Jr)
    (fonNBAt_of (fonDetach E own G Rs F τz d Jr))

theorem proof_feoAfterNodeOk_of (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop)
    (hT : FonTakeOk M sem E own G Rs F τz d Jr) (hG : FonGiveOk M sem E own G Rs F τz d Jr) :
    FeoAfterAt (fun l₀ => ∃ lab, l₀ = .node lab) M sem E own G Rs F τz d Jr := by
  have hall := fon_after_of (fwdBindOk E own G Rs F τz d Jr) (fwdFlushOk E own G Rs F τz d Jr)
    (fonNBAt_of (proof_fonLblOk_or (proof_fonLblOk_or (fonDetach E own G Rs F τz d Jr) hT)
      (proof_fonLblOk_or hG proof_fonLblOk_made)))
  have e : (fun l₀ : MvLbl 𝔸 W Fml Y => ∃ lab, l₀ = .node lab) = fun l₀ => ∃ lab, l₀ = .node lab ∧
      ((fonIsDetach lab ∨ fonIsTake lab) ∨ (fonIsGive lab ∨ fonIsMade lab)) := by
    funext l₀
    refine propext ⟨fun ⟨lab, h⟩ => ⟨lab, h, ?_⟩, fun ⟨lab, h, _⟩ => ⟨lab, h⟩⟩
    cases lab <;> (delta fonIsGive; delta fonIsTake; delta fonIsDetach; delta fonIsMade; simp)
  rw [e]
  exact hall

end

end SSA.V7f394f5c.SC.Pool
