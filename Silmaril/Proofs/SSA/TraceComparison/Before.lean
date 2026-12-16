module

public import Silmaril.SSA.TraceComparison.Defs

/-! Stepwise comparison up to feedback for Neel Krishnaswami's pool system. -/

public section

universe u

namespace SSA.Pool.RoundPrefix

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml Y}
  {σ : Cfg 𝔸 S W Fml (Y ⊕ A)} {ρ : Cfg 𝔸 S W Fml Y}
  {D : Finset 𝔸} {q q' : E.Q} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

namespace Proofs

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem paired {t : 𝔸} {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {b : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (r : PRel (Bnd d) InlRel σ ρ) (ha : σ.pool.val t = some (a, p))
    (hb : ρ.pool.val t = some (b, p)) : b = Tree.bind a (Sum.elim Tree.ret d) := by
  obtain ⟨b', hb', hr⟩ := r.thr ha
  exact (Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))).1.trans hr

theorem sim (d : A → Tree (thrSigF 𝔸 Fml S).R Y) :
    Sys.Sim (before M sem E) (sys M sem E) (Continues d) := by
  constructor
  · rintro _ ⟨D, ρ, q⟩ _ ⟨hD, hq, r⟩ ⟨hn, hf, hs, hd⟩
    cases hD
    cases hq
    obtain ⟨ρ', hs', r'⟩ := hs.rel r fun a b p ha hb hbot => by
      rw [paired r ha hb]
      exact head_bnd d hbot (fun z e => hn ⟨z, p, e ▸ ha⟩)
    exact ⟨_, .mk (r.fitsAt hf) hs' hd, rfl, rfl, r'⟩
  · rintro _ ⟨D, ρ, q⟩ b _ ⟨hD, hq, r⟩ ⟨hf, ⟨l, hl, he⟩, hm, hf', hd⟩
    cases hD
    cases hq
    obtain ⟨l', ρ', hm', r', hl'⟩ := hm.rel r
    cases lrel_inl hl.flip hl'
    exact ⟨b, _, .mk (r.fitsAt hf) he hm' (r'.fits_iff.mpr hf') hd, id, rfl, rfl, r'⟩
  · rintro _ _ ⟨_, _, r⟩ ⟨t, p, ht⟩
    obtain ⟨b, hb, he⟩ := r.thr ht
    exact ⟨t, p, by rwa [show b = _ from he, Tree.bot_bind] at hb⟩

theorem divAt (r : PRel (Bnd d) InlRel σ ρ)
    (hv : DivBefore M sem E D σ q q') : DivAt M sem E D ρ q q' := by
  obtain ⟨B, σ', hr, hd⟩ := hv
  have h : Continues d (D, σ, q) (D, ρ, q) := ⟨rfl, rfl, r⟩
  obtain ⟨⟨C, ρ', q''⟩, hr', h'⟩ := (sim d).reach h hr
  cases h'.2.1
  exact ⟨C, ρ', hr', (sim d).div h' hd⟩

end Proofs
end SSA.Pool.RoundPrefix
