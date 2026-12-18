module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdFlushA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdFlush
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_ffl_flush {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E own G Rs F τz d Jr) {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q} (n : ℕ) :
    ∀ (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (Dl : Finset 𝔸) (σl : Cfg 𝔸 S W Fml Z),
      x.pool.lk.dom.card = n →
      FwdAtW M sem E own G Rs F τz d θ pre gh x r (Dl, σl, Sum.inl x) →
      ∃ (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
        (l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
        Relation.ReflTransGen
          (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b ∧
            LzStepTo M sem E G Rs F (θ • r.2.1).toTbl x'.env.free x'.seen a b)
          (Dl, σl, Sum.inl x) l' ∧
        FwdAt M sem E own G Rs F τz d θ pre gh x' r l' ∧
        x'.priv = x.priv ∧ x'.env = x.env ∧ x.seen ⊆ x'.seen ∧ x'.pool.pool = x.pool.pool ∧
        (∀ m e, x'.pool.lk.val m = some e → x.pool.lk.val m = some e) ∧ x'.pool.th = x.pool.th := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x Dl σl hn hat
  by_cases hd : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x.priv → CpReason x.pool.lk x.priv (x.wait ∪ x.env.free) ℓ
  · exact ⟨x, _, Relation.ReflTransGen.refl, { toFwdAtW := hat, dirty := hd }, rfl, rfl,
      Finset.Subset.rfl, rfl, fun _ _ h => h, rfl⟩
  · classical
    push Not at hd
    obtain ⟨ℓ₀, R₀, p₀, hl₀, hP₀, hn₀⟩ := hd
    obtain ⟨ρ, hρ⟩ := hat.cpShare

    set T : Finset 𝔸 := (x.pool.lk.dom \ x.priv).filter fun a =>
      ¬ CpReason x.pool.lk x.priv (x.wait ∪ x.env.free) a ∧
        ∃ (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val a = some (R, .free p) with hT
    have hmemT : ∀ (a : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val a = some (R, .free p) →
        a ∉ x.priv → ¬ CpReason x.pool.lk x.priv (x.wait ∪ x.env.free) a → a ∈ T :=
      fun a R p ha haP hn => Finset.mem_filter.2
        ⟨Finset.mem_sdiff.2 ⟨FMap.mem_dom_of_eq_some ha, haP⟩, hn, R, p, ha⟩
    obtain ⟨ℓ, hℓT, hmin⟩ := Finset.exists_min_image T ρ ⟨ℓ₀, hmemT ℓ₀ R₀ p₀ hl₀ hP₀ hn₀⟩
    obtain ⟨hℓs, hnr, R, p, hlk⟩ := Finset.mem_filter.1 hℓT
    have hℓP : ℓ ∉ x.priv := (Finset.mem_sdiff.1 hℓs).2
    have h1 : Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names
        (x.wait ∪ x.env.free) := by
      by_contra h
      exact hnr (.name hlk hℓP h)

    have hmin' : ∀ a : 𝔸, (p.2.2.1.val a).isSome → a ∉ x.priv →
        ∀ (R' : Fml) (p' : Part 𝔸 W Fml), x.pool.lk.val a = some (R', .free p') → ρ ℓ ≤ ρ a := by
      intro a hpa haP R' p' ha
      refine hmin a (hmemT a R' p' ha haP fun hr => hnr (.cell hlk hℓP ?_ hr))
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hpa
      exact FMap.mem_dom_of_eq_some hc
    obtain ⟨x₁, ⟨D₁, σ₁, q₁⟩, hmv, hst, hpv₁, henv₁, hsn₁, hpl₁, hlk₁, hth₁, hcard, hat₁⟩ :=
      ffl_step H hat hlk hℓP h1 hρ hmin'
    have hq : q₁ = Sum.inl x₁ := hat₁.st
    subst hq
    obtain ⟨x', l', hrt, hat', hpv', henv', hsn', hpl', hlk', hth'⟩ :=
      ih _ (hn ▸ hcard) x₁ D₁ σ₁ rfl hat₁
    have hV : x'.env.free ⊆ x₁.env.free := by rw [henv']
    exact ⟨x', l', Relation.ReflTransGen.head ⟨hmv, hst.mono hV hsn'⟩ hrt, hat',
      hpv'.trans hpv₁, henv'.trans henv₁, hsn₁.trans hsn', hpl'.trans hpl₁,
      fun m e h => hlk₁ m e (hlk' m e h), hth'.trans hth₁⟩

theorem proof_fwdFlushOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FwdFlushOk M sem E own G Rs F τz d Jr := by
  intro H θ pre gh x r l hat
  obtain ⟨Dl, σl, ql⟩ := l
  have hq : ql = Sum.inl x := hat.st
  subst hq
  exact proof_ffl_flush H _ x Dl σl rfl hat

end

end SSA.V7f394f5c.SC.Pool
