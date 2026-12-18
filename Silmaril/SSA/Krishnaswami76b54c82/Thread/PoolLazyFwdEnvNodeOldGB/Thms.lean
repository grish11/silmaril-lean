module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldGA.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldGB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldGB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (tkn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem fog_tok_eq {g : Part 𝔸 W Fml} {a : 𝔸} {Q Q' : Fml} (h1 : Sub (runTok W a Q) g)
    (h2 : Sub (runTok W a Q') g) : Q = Q' :=
  proof_fog_tok_eq h1 h2

theorem fog_tok_excl {a b c : Part 𝔸 W Fml} {n : 𝔸} (h : Join a b c) (ha : n ∈ a.2.2.2.dom)
    (hb : n ∈ b.2.2.2.dom) : False :=
  proof_fog_tok_excl h ha hb

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem fog_tkn_strip (P : Finset 𝔸) (g : Part 𝔸 W Fml) : tkn g ⊆ tkn (stripTok P g) ∪ P :=
  proof_fog_tkn_strip P g

theorem fog_stop_dec {gL gL' g g' R g₁r pq : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    {T₀ T₀' : Tbl 𝔸 W Fml}
    (hR : Join gL R g) (hR' : Join gL' R g') (hok : EAct sem T₀ gL (.stop a pq) T₀' gL')
    (hj : Join g₁r (runTok W a Q) g) (hj2 : Join pq g' g₁r) :
    ∃ g₁, Join g₁ (runTok W a Q) gL ∧ Join pq gL' g₁ :=
  proof_fog_stop_dec hR hR' hok hj hj2

theorem fog_gone_dec {gL gL' g g' R pq : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    {T₀ T₀' : Tbl 𝔸 W Fml}
    (hR : Join gL R g) (hR' : Join gL' R g') (hok : EAct sem T₀ gL (.stop a pq) T₀' gL')
    (hj : Join g' (runTok W a Q) g) :
    Join gL' (runTok W a Q) gL :=
  proof_fog_gone_dec hR hR' hok hj

end

end SSA.V76b54c82.SC.Pool
