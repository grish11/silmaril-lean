module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI4.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KTbl.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarry
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4CarryOk'_of (hB : S4OwnBackOk (Y := Y) M sem own)
    (hK : S4EnvLaterOk M sem E own G F Jr J sd c τ)
    (hC : S4CarryCoreOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4CarryOk' M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls r hFr hTk hRc L₁ L₂ pj hL pi hpi hNE g₀ hg₀ m q hget hside k hk hNG
  have hpjL : pj ∈ Ls := by rw [hL]; simp
  have hpiL : pi ∈ Ls := by rw [hL]; simp [hpi]
  have hstart := hB (hFr.i1 pj hpjL).fwd.toFwdAtW g₀ hg₀
  have hsub := hK t ot u Ls r hFr hTk hRc L₁ L₂ pj hL pi hpi _ hstart
  have hT : pj.2.r.2.1.toTbl = pi.2.r.2.1.toTbl :=
    (s4TblOk sem M E own G F Jr J sd c τ t ot u Ls r hFr pj hpjL).trans
      (s4TblOk sem M E own G F Jr J sd c τ t ot u Ls r hFr pi hpiL).symm
  exact hC H t ot u Ls r hFr pi hpiL hNE pj.2.r.2.1 _ hT hsub m q hget hside k hk hNG

theorem proof_s4CarryKOk'_of (hB : S4OwnBackOk (Y := Y) M sem own)
    (hK : S4EnvStageOk M sem E own G F Jr J sd c τ)
    (hC : S4CarryCoreOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4CarryKOk' M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls θ pre gh x r l hFr hTk hRc hat pi hpi hNE g₀ hg₀ m q hget hside k hk hNG
  have hpiL : pi ∈ Ls := List.mem_of_mem_tail hpi
  have hstart := hB hat.toFwdAtW g₀ hg₀
  have hsub := hK t ot u Ls r hFr hTk hRc pi hpi _ hstart
  have hT : r.2.1.toTbl = pi.2.r.2.1.toTbl :=
    (s4TblOk sem M E own G F Jr J sd c τ t ot u Ls r hFr pi hpiL).symm
  exact hC H t ot u Ls r hFr pi hpiL hNE r.2.1 _ hT hsub m q hget hside k hk hNG

end

end SSA.V7f394f5c.SC.Pool
