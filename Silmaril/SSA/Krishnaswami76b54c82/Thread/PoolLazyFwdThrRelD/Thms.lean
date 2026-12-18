module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdFlush.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrRelC.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrRelD

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrRelD
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (markHeld stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (tkn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem ftr2_markHeld_join {H : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (he : Disjoint e.2.2.1.dom H) : Join (markHeld H a) e (markHeld H b) :=
  proof_ftr2_markHeld_join h he

theorem ftr2_shown_join {H P : Finset 𝔸} {a e b : Part 𝔸 W Fml} (h : Join a e b)
    (hP : Disjoint (tkn e) P) (hH : Disjoint e.2.2.1.dom H) :
    Join (markHeld H (stripTok P a)) e (markHeld H (stripTok P b)) :=
  proof_ftr2_shown_join h hP hH

theorem ftrOutOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtrOutOk M sem E own G Rs F τz d Jr :=
  proof_ftrOutOk E own G Rs F τz d Jr

end

end SSA.V76b54c82.SC.Pool
