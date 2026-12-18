module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KKeepMv
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

variable {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}

def OLNotGivenStOk : Prop :=
  ∀ (s t : 𝔸) (e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
    (O O' : OLRd M sem E G F c τ Jr), OLSt own s O O' → e'.1 = e.1 →
    ∀ n, NotGiven M sem G F c c' τ Jr t e O n → NotGiven M sem G F c c' τ Jr t e' O' n

end

end SSA.V7f394f5c.SC.Pool
