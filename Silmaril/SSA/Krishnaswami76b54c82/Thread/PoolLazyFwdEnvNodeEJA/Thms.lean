module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEJ.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeEJA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeEJA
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

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
theorem fej_shown_nocell {H P : Finset 𝔸} {y k z : Part 𝔸 W Fml} (hj : Join y k z)
    (hk : Disjoint (tkn k) P) (hc : k.2.2.1 = emp) :
    Join (markHeld H (stripTok P y)) k (markHeld H (stripTok P z)) :=
  proof_fej_shown_nocell hj hk hc

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] in
theorem fej_fork_fitsAt {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z g' : Part 𝔸 W Fml} {a : 𝔸}
    {Q : Fml} {T' : Tbl 𝔸 W Fml} (h : EAct sem σ.toTbl g (.fork a Q) T' g')
    (hF : FitsAt sem σ g z) (ha : a ∉ z.2.2.2.dom) :
    ∃ z', FitsAt sem (σ.withTbl T') g' z' :=
  proof_fej_fork_fitsAt h hF ha

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem fej_tkn_hdls (p : Part 𝔸 W Fml) : p.2.1.dom ⊆ tkn p :=
  proof_fej_tkn_hdls p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem fej_tkn_runs (p : Part 𝔸 W Fml) : p.2.2.2.dom ⊆ tkn p :=
  proof_fej_tkn_runs p

theorem feeNodeFork (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FeeNodeLblAt Lbl.isFork M sem E own G Rs F τz d Jr :=
  proof_feeNodeFork E own G Rs F τz d Jr

end

end SSA.V76b54c82.SC.Pool
