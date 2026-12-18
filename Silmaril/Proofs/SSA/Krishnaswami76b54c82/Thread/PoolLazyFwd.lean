module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwd
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem PreLink.proof_of_mem {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {θ : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {start : Prop}
    {Dr Dl : Finset 𝔸} (h : ∀ b ∈ pre', b ∈ pre) : PreLink θ pre pre' start Dr Dl :=
  fun b hb => Or.inl (h b hb)

theorem PreLink.proof_mono {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {θ : FinPerm 𝔸} {pre₀ pre pre' : List (𝔸 × 𝔸)} {start : Prop}
    {Dr Dl : Finset 𝔸} (h : PreLink θ pre pre' start Dr Dl) (hs : ∀ b ∈ pre, b ∈ pre₀) :
    PreLink θ pre₀ pre' start Dr Dl :=
  fun b hb => (h b hb).imp (hs b) id

theorem PreLink.proof_refl {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {start : Prop} {Dr Dl : Finset 𝔸} :
    PreLink θ pre pre start Dr Dl :=
  PreLink.proof_of_mem fun _ hb => hb

theorem PreKn.proof_keep {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {start : Prop}
    {Dr Dr' Dl Dl' : Finset 𝔸} (h : PreKn θ pre Dr Dl) (hl : PreLink θ pre pre' start Dr Dl)
    (hag : ∀ a ∈ Dr, θ a ∈ Dl → θ' a = θ a) (hr : Dr ⊆ Dr') (hll : Dl ⊆ Dl') :
    PreKn θ' pre' Dr' Dl' ∧ ∀ b ∈ pre', b ∈ pre → θ'⁻¹ b.2 = θ⁻¹ b.2 := by
  have key : ∀ u : 𝔸, u ∈ Dl → θ⁻¹ u ∈ Dr → θ'⁻¹ u = θ⁻¹ u := by
    intro u hu hn
    have e : θ' (θ⁻¹ u) = u := by
      rw [hag _ hn (by simpa using hu)]; simp
    calc θ'⁻¹ u = θ'⁻¹ (θ' (θ⁻¹ u)) := by rw [e]
      _ = θ⁻¹ u := by simp
  refine ⟨fun b hb => ?_, fun b _ hb => key _ (h b hb).1 (h b hb).2⟩
  rcases hl b hb with hb' | ⟨-, h1, h2⟩
  · exact ⟨hll (h b hb').1, by rw [key _ (h b hb').1 (h b hb').2]; exact hr (h b hb').2⟩
  · exact ⟨hll h1, by rw [key _ h1 h2]; exact hr h2⟩

theorem proof_fwdMoveOk_of {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
 {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (hE : FwdMoveEnvOk M sem E own G Rs F τz d Jr)
    (hT : FwdMoveThrOk M sem E own G Rs F τz d Jr)
    (hC : FwdMoveContOk M sem E own G Rs F τz d Jr) :
    FwdMoveOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x D σr σr' q q' B N lb z l acc hat hfit hmv hMv hF hB hck htk hst hJ ho hp ho'
  rcases hmv with ⟨hrs, hacc⟩ | ⟨l₀, hl, henv⟩
  · cases hrs with
    | thr hl hb =>
      exact hT H θ pre gh x D σr σr' q q' B N lb _ z l acc hat hfit hl hb hacc hMv hF hB
        (fun lz => htk lz (RsThr.thr hl hb)) (fun a p => hst a p (RsThr.thr hl hb)) hJ ho hp ho'
    | resume h1 h2 h3 =>
      exact hC H θ pre gh x D σr σr' _ _ ∅ ∅ _ _ _ _ z l acc hat hfit (RsThr.resume h1 h2 h3)
        hacc hMv hF hB (fun lz => htk lz (RsThr.resume h1 h2 h3)) hJ ho hp ho'
  · exact hE H θ pre gh x D σr σr' q q' B N lb l₀ z l acc hat hfit hl henv hMv hF hB
      (hck l₀ hl henv).1 (hck l₀ hl henv).2 hJ ho hp ho'

end

end SSA.V76b54c82.SC.Pool
