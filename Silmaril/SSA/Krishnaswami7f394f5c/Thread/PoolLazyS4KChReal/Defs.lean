module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KChReal
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 X']

def ChRel (π : FinPerm 𝔸) (T T₂ : Tbl 𝔸 W Fml) : Prop :=
  (∀ (n : 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)), T.lk.val n = some e → e.2.isHeld = false →
    T₂.lk.val (π n) = some (π • e)) ∧
  (∀ (a : 𝔸) (Q : Fml) (p : Part 𝔸 W Fml), T.th.val a = some (Q, .stopped p) →
    T₂.th.val (π a) = some (π • ((Q, .stopped p) : Fml × ThrE (Part 𝔸 W Fml))))

end

end SSA.V7f394f5c.SC.Pool
