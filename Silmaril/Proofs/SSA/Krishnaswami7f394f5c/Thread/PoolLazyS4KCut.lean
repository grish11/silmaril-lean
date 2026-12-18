module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCut
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (RdL)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4RestCut_single {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {A' : Type u} {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
    (p : RdL M sem E G F c τ Jr) :
    S4RestCut M sem E G F Jr c τ [p] := by
  intro L₁ L₂ pj hL pi hpi
  rcases L₁ with _ | ⟨a, L₁⟩
  · simp only [List.nil_append, List.cons.injEq] at hL
    obtain ⟨-, rfl⟩ := hL
    exact (List.not_mem_nil hpi).elim
  · simp at hL

theorem proof_s4FirstCutOk : S4FirstCutOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H D σr σ g o sn _ _ _ _ _ _ _ _ _ _ _ _ _ hSt t ot u p hF
  refine ⟨?_, proof_s4RestCut_single p⟩
  obtain ⟨T, t₀, a, p₀, ot₀, hσ, -⟩ := hSt.one
  have hR := hF.fr.rounds.rounds p.1 (List.mem_map_of_mem (List.mem_singleton_self p))
  have hrel := hR.rel
  rw [hF.head] at hrel
  obtain ⟨uD, uσ, uq⟩ := u
  obtain ⟨ρ₁, hP, hJ, -⟩ := hrel
  cases hJ with
  | mk hsp _ _ _ _ =>
    intro s hs
    rcases hsp.tok.mem_dom.1 hs with hs | hs
    · rw [hP.tok] at hs
      change s ∈ σr.tok.dom at hs
      rw [hσ] at hs
      change s ∈ (tokOne t₀ ot₀).dom at hs
      have hst : s = t₀ := by
        by_contra hne
        obtain ⟨b, hb⟩ := FMap.mem_dom_iff.1 hs
        rw [tokOne_val_of_ne hne ot₀] at hb
        cases hb
      subst hst
      have hpool : (Cfg.one T s (c a) p₀ ot₀ : Cfg 𝔸 S W Fml (Y ⊕ A)).pool.val s =
          some (c a, p₀) := FMap.val_single_self _ _
      rw [← hσ] at hpool
      obtain ⟨c₁, hρ, -⟩ := hP.thr hpool
      exact Finset.mem_union_left _ (hsp.pool.mem_dom.2 (Or.inl (FMap.mem_dom_of_eq_some hρ)))
    · change s ∈ (FMap.empty : FMap 𝔸 Fml).dom at hs
      simp at hs

end

end SSA.V7f394f5c.SC.Pool
