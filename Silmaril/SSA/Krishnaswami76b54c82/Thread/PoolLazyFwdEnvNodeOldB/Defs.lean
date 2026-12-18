module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

def fonIsDetach : SSA.Pool.Lbl 𝔸 W Fml → Prop | .detach _ => True | _ => False

def fonIsTake : SSA.Pool.Lbl 𝔸 W Fml → Prop
  | .acquire _ _ => True | .join _ _ => True | .destroy _ _ => True | _ => False

def fonIsGive : SSA.Pool.Lbl 𝔸 W Fml → Prop | .release _ _ => True | .stop _ _ => True | _ => False

end

end SSA.V76b54c82.SC.Pool
