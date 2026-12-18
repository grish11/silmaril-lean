module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFut.Thms
public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStagePrefix

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStagePrefix
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt stripTok tk)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start lzOf)
open _root_.SSA.Vb0560279.SC.Pool (Cfg.idle)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn PreOut)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf LzThr)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A' Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A']
  [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

theorem merge_reach (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : SSA.Pool.Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} (F : E.Q → Prop) {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {C : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml} {ot : Option Fml} {q : E.Q}
    (htD : t ∈ D) (hF : Fits sem (Cfg.one T t (Tree.bind C d) p ot) (E.part q))
    {v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (E.resume M sem d F).Q}
    (hr : (sys M sem (E.resume M sem d F)).Reach
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), E.part q, q)) v₁) :
    ∃ u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
      (sys M sem E).Reach (D, Cfg.one T t (Tree.bind C d) p ot, q) u₁ ∧ BRel sem E d v₁ u₁ :=
  proof_merge_reach hW hM F htD hF hr

theorem merge_reach_marked (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : SSA.Pool.Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {C : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml} {ot : Option Fml} {q : E.Q}
    (htD : t ∈ D) (hF : Fits sem (Cfg.one T t (Tree.bind C d) p ot) (E.part q))
    {m₁ m₂ v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (E.resume M sem d fun _ => False).Q}
    (hr₁ : (sys M sem (E.resume M sem d fun _ => False)).Reach
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), E.part q, q)) m₁)
    (hm : (sys M sem (E.resume M sem d fun _ => False)).move m₁ true m₂)
    (hr₂ : (sys M sem (E.resume M sem d fun _ => False)).Reach m₂ v₁) :
    ∃ ua ub u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
      (sys M sem E).Reach (D, Cfg.one T t (Tree.bind C d) p ot, q) ua ∧
      (sys M sem E).move ua true ub ∧ (sys M sem E).Reach ub u₁ ∧ BRel sem E d v₁ u₁ :=
  proof_merge_reach_marked hW hM htD hF hr₁ hm hr₂

theorem merge_inf (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : SSA.Pool.Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {C : Tree (thrSigF 𝔸 Fml S).R Z} {p : Part 𝔸 W Fml} {ot : Option Fml} {q : E.Q}
    (htD : t ∈ D) (hF : Fits sem (Cfg.one T t (Tree.bind C d) p ot) (E.part q))
    (hi : (sys M sem (E.resume M sem d fun _ => False)).Inf
      (D, Cfg.one T t C p ot, ((Cfg.idle : Cfg 𝔸 S W Fml Y), E.part q, q))) :
    (sys M sem E).Inf (D, Cfg.one T t (Tree.bind C d) p ot, q) :=
  proof_merge_inf hW hM htD hF hi

theorem lazy_prefix_fut (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G)
    {F : E.Q → Prop}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml (Y ⊕ A')} {g : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hP : PreStart M sem E G Rs F D σ g o sn)
    (hg : g = stripTok o.priv o.prod) (hO : PreOut σ o)
    (hi : (Sys.Fut (sys M sem ((Env.lazyOf M sem E G Rs F).gate fun q => F (lzOf q).env.env)))
      (lzFQ F) lzBQ (D, σ, (Sum.inl (LzSt.start S Y g o sn), false))) :
    (Sys.Fut (sys M sem (Env.goOn M sem E F d))) (goFQ₀ F) goBQ₀
        (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) ∨
      ∃ (D₁ : Finset 𝔸) (σ₁ σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')) (g₁ z₀ : Part 𝔸 W Fml)
        (o₁ : LibSt 𝔸 S W Fml Y E.Q) (sn₁ B : Finset 𝔸) (s : 𝔸) (z : Y ⊕ A') (r : Part 𝔸 W Fml)
        (tk : Option Fml) (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)),
        (sys M sem (Env.goOn M sem E F d)).Reach
          (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o))
          (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) ∧
        ((∃ b, z = Sum.inr b) → F o₁.env ∨
          ∃ m₁ m₂, (sys M sem (Env.goOn M sem E F d)).Reach
              (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) m₁ ∧
            (sys M sem (Env.goOn M sem E F d)).move m₁ true m₂ ∧
            (sys M sem (Env.goOn M sem E F d)).Reach m₂
              (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁))) ∧
        PreStart M sem E G Rs F D₁ σ₁ g₁ o₁ sn₁ ∧
        g₁ = stripTok o₁.priv o₁.prod ∧ PreOut σ₁ o₁ ∧
        FitsAt sem σ₁ g₁ z₀ ∧
        LzThr M sem (Env.liberal M sem E F) G Rs (LzSt.start S Y g₁ o₁ sn₁) B B
          (.cont s z r tk) x₁ ∧
        Move sem σ₁ g₁ (.cont s z r tk) σ₂ (shown x₁) ∧ Fits sem σ₂ (shown x₁) ∧
        Disjoint B (D₁ ∪ supp (𝔸 := 𝔸) z₀.1) ∧
        (Sys.Fut (sys M sem (Env.lazyOf M sem E G Rs F))) (lzFQ₀ F) lzBQ₀
          (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁) ∧
        (sys M sem (Env.lazyOf M sem E G Rs F)).Reach
          (D, σ, Sum.inl (LzSt.start S Y g o sn))
          (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁) :=
  proof_lazy_prefix_fut hW hI hM hN d hP hg hO hi

theorem lazy_prefix (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G)
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (d : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R Y)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml (Y ⊕ A')} {g : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (hP : PreStart M sem E G Rs (fun _ => False) D σ g o sn)
    (hg : g = stripTok o.priv o.prod) (hO : PreOut σ o)
    (hi : (sys M sem ((Env.lazyOf M sem E G Rs fun _ => False).gate fun _ => False)).Inf
      (D, σ, (Sum.inl (LzSt.start S Y g o sn), false))) :
    (sys M sem (Env.goOn M sem E (fun _ => False) d)).Inf
        (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) ∨
      ∃ (D₁ : Finset 𝔸) (σ₁ σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')) (g₁ z₀ : Part 𝔸 W Fml)
        (o₁ : LibSt 𝔸 S W Fml Y E.Q) (sn₁ B : Finset 𝔸) (s : 𝔸) (z : Y ⊕ A') (r : Part 𝔸 W Fml)
        (tk : Option Fml) (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)),
        (sys M sem (Env.goOn M sem E (fun _ => False) d)).Reach
          (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o))
          (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁)) ∧
        ((∃ b, z = Sum.inr b) →
          ∃ m₁ m₂, (sys M sem (Env.goOn M sem E (fun _ => False) d)).Reach
              (D, σ, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g, o)) m₁ ∧
            (sys M sem (Env.goOn M sem E (fun _ => False) d)).move m₁ true m₂ ∧
            (sys M sem (Env.goOn M sem E (fun _ => False) d)).Reach m₂
              (D₁, σ₁, ((Cfg.idle : Cfg 𝔸 S W Fml Y), g₁, o₁))) ∧
        PreStart M sem E G Rs (fun _ => False) D₁ σ₁ g₁ o₁ sn₁ ∧
        g₁ = stripTok o₁.priv o₁.prod ∧ PreOut σ₁ o₁ ∧
        FitsAt sem σ₁ g₁ z₀ ∧
        LzThr M sem (Env.liberal M sem E fun _ => False) G Rs (LzSt.start S Y g₁ o₁ sn₁) B B
          (.cont s z r tk) x₁ ∧
        Move sem σ₁ g₁ (.cont s z r tk) σ₂ (shown x₁) ∧ Fits sem σ₂ (shown x₁) ∧
        Disjoint B (D₁ ∪ supp (𝔸 := 𝔸) z₀.1) ∧
        (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Inf
          (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁)
        ∧ (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach
            (D, σ, Sum.inl (LzSt.start S Y g o sn)) (D₁ ∪ B ∪ supp (𝔸 := 𝔸) z₀.1, σ₂, Sum.inl x₁) :=
  proof_lazy_prefix hW hI hM hN d hP hg hO hi

end

end SSA.V76b54c82.SC.Pool
