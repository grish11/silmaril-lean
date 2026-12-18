module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvLem.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqA.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqB.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KOpqB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt LibSt.start)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OpaqueRd roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

theorem liberal_move_start {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {q : E.Q} {g : Part 𝔸 W Fml} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    {x' : LibSt 𝔸 S W Fml X E.Q}
    (h : (Env.liberal M sem E F).move (LibSt.start S X g q) B N l acc x') :
    ∃ q', x' = LibSt.start S X (E.part q') q' ∧ E.move q B N l acc q' ∧
      MvOk sem (E.part q) l (E.part q') :=
  proof_liberal_move_start h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem MvOk.frame' {X : Type u} {g g' f gf g'f : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : MvOk sem g l g') (hgf : Join g f gf) (hgf' : Join g' f g'f) : MvOk sem gf l g'f :=
  MvOk.proof_frame' h hgf hgf'

theorem opqEnvOk (F : E.Q → Prop) : OpqEnvOk M sem E F :=
  proof_opqEnvOk F

theorem bstep_split_right {σ₂ ρ B σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {Bn N : Finset 𝔸}
    {l₀ : MvLbl 𝔸 W Fml Y} (hsp : Split σ₂ ρ B) (hs : s ∈ B.pool.dom)
    (hst : BStep M sem σ₂ s Bn N l₀ σ₂') (hout : ρ.out.val s = none)
    (htok : ∀ a ∈ Bn, ρ.tok.val a = none) :
    ∃ B', Split σ₂' ρ B' ∧ BStep M sem B s Bn N l₀ B' :=
  proof_bstep_split_right hsp hs hst hout htok

theorem BStep.new_disj {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {Bn N : Finset 𝔸}
    {l₀ : MvLbl 𝔸 W Fml Y} (hst : BStep M sem σ₂ s Bn N l₀ σ₂') :
    ∀ l₁, l₀ = .node l₁ → Disjoint l₁.new (σ₂.pool.dom ∪ σ₂.out.dom) :=
  BStep.proof_new_disj hst

theorem BStep.mvOk {σ₂ σ₂' : Cfg 𝔸 S W Fml Y} {s : 𝔸} {Bn N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Y} {g g₁ g₁' : Part 𝔸 W Fml}
    (hb : BStep M sem σ₂ s Bn N l σ₂') (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hside' : BigJoin (σ₂'.part g) σ₂'.slots g₁') (hout : s ∉ σ₂.out.dom)
    (htok : ∀ a ∈ Bn, σ₂.tok.val a = none) : MvOk sem g₁ l g₁' :=
  BStep.proof_mvOk hb hside hside' hout htok

theorem opqEarlyOk (F : E.Q → Prop) : OpqEarlyOk M sem E F :=
  proof_opqEarlyOk F

theorem opq_move {G : Finset 𝔸} {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e e' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    {acc : Bool}
    (hW : NomSepAlg.W1 𝔸 W) (hN : (Env.liberal M sem E F).Named G)
    (hO : OpaqueRd M sem F c e r)
    (hg₁ : BigJoin (e.2.2.1.part ((Env.liberal M sem E F).part e.2.2.2.2)) e.2.2.1.slots e.2.2.2.1)
    (hpo : Disjoint e.2.2.1.pool.dom e.2.2.1.out.dom)
    (htk : e.2.2.2.1.2.2.2.dom ⊆ e.1)
    (hres : ∀ a ∈ e.2.1.out.dom, e.2.2.1.tok.val a = none)
    (hm : (sys M sem (Env.goOn M sem E F (Tree.go c))).move e acc e') :
    ∃ r', (sys M sem (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F)
        (Tree.go c))).move r acc r' ∧ OpaqueRd M sem F c e' r' :=
  proof_opq_move hW hN hO hg₁ hpo htk hres hm

theorem opaqueRd_start {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml (Y ⊕ A)) (B : Cfg 𝔸 S W Fml Y) (gB : Part 𝔸 W Fml)
    (o : LibSt 𝔸 S W Fml Y E.Q) (hnil : B.toTbl = Tbl.nil)
    (hbj : BigJoin (B.part ((Env.liberal M sem E F).part o)) B.slots gB) :
    OpaqueRd M sem F c (D, σ, (B, gB, o))
      (D, σ, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), gB,
        LibSt.start S Y gB ((B, gB, o) : (Env.roundEnv M sem E F).Q))) :=
  proof_opaqueRd_start D σ B gB o hnil hbj

end

end SSA.V76b54c82.SC.Pool
