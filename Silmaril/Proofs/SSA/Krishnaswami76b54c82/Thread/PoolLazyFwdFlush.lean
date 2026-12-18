module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdFlushA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdFlush
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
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
          (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) (Dl, σl, Sum.inl x) l' ∧
        FwdAt M sem E own G Rs F τz d θ pre gh x' r l' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x Dl σl hn hat
  by_cases hd : ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x.priv →
      ¬ Disjoint (MvLbl.node (.release ℓ p) : MvLbl 𝔸 W Fml Z).names (x.wait ∪ x.env.free) ∨
      (∃ (ℓ' : 𝔸) (R' : Fml) (p' : Part 𝔸 W Fml), ℓ' ∈ p.2.2.1.dom ∧ ℓ' ∉ x.priv ∧
        x.pool.lk.val ℓ' = some (R', .free p'))
  · exact ⟨x, _, Relation.ReflTransGen.refl, { toFwdAtW := hat, dirty := hd }⟩
  · push Not at hd
    obtain ⟨ℓ, R, p, hlk, hℓP, h1, h2⟩ := hd
    obtain ⟨x₁, ⟨D₁, σ₁, q₁⟩, hmv, hcard, hat₁⟩ :=
      ffl_step H hat hlk hℓP h1 fun ℓ' R' p' hd hP' => h2 ℓ' R' p' hd hP'
    have hq : q₁ = Sum.inl x₁ := hat₁.st
    subst hq
    obtain ⟨x', l', hrt, hat'⟩ := ih _ (hn ▸ hcard) x₁ D₁ σ₁ rfl hat₁
    exact ⟨x', l', Relation.ReflTransGen.head hmv hrt, hat'⟩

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

end SSA.V76b54c82.SC.Pool
