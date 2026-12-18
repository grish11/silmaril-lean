module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRdOpq.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryK

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryK
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF)

section

variable {L : Type*} [SepAlg L]

theorem kl_split_sub {ι : Type*} [DecidableEq ι] {f : ι → L} {s t : Finset ι} {x : L}
    (hts : t ⊆ s) (hx : BigJoin f s x) : ∃ y z, BigJoin f t y ∧ Join y z x :=
  proof_kl_split_sub hts hx

theorem kl_rest {σj Bj ρj s2j U σi ρi Bi s2i a c : L}
    (h1 : Join σj s2j U) (h2 : Join ρj Bj s2j) (h3 : Join σi s2i U) (h4 : Join ρi Bi s2i)
    (h5 : Join σi ρi a) (h6 : Join c a ρj) : ∃ rj, Join σj Bj rj ∧ Join rj c Bi :=
  proof_kl_rest h1 h2 h3 h4 h5 h6

theorem kl_sub {lL gBj y g σj xs yb Bj xb gBi yc Bi xc rj c xsb xd : L}
    (hg : Join gBj y g) (hy : Join σj xs y) (hgBj : Join lL yb gBj) (hyb : Join Bj xb yb)
    (hgi : Join lL yc gBi) (hyc : Join Bi xc yc) (hBi : Join rj c Bi) (hrj : Join σj Bj rj)
    (hxc : Join xsb xd xc) (hxsb : Join xs xb xsb) : Sub g gBi :=
  proof_kl_sub hg hy hgBj hyb hgi hyc hBi hrj hxc hxsb

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem kl_po_left {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} (h : Split σ σ₁ σ₂) {s : 𝔸}
    (hs : s ∈ σ.pool.dom ∪ σ.out.dom) (hk : s ∈ σ₁.tok.dom) : s ∈ σ₁.pool.dom ∪ σ₁.out.dom :=
  proof_kl_po_left h hs hk

theorem kl_po_right {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} (h : Split σ σ₁ σ₂) {s : 𝔸}
    (hs : s ∈ σ.pool.dom ∪ σ.out.dom) (hk : s ∈ σ₂.tok.dom) : s ∈ σ₂.pool.dom ∪ σ₂.out.dom :=
  proof_kl_po_right h hs hk

theorem kl_tok_right {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} (h : Split σ σ₁ σ₂) {s : 𝔸}
    (hs : s ∈ σ₂.pool.dom ∪ σ₂.out.dom) (hk : s ∈ σ.tok.dom) : s ∈ σ₂.tok.dom :=
  proof_kl_tok_right h hs hk

theorem kl_out_B {σ₂ ρ B : Cfg 𝔸 S W Fml X} (h : Split σ₂ ρ B) (hρ : ρ.out = FMap.empty) :
    B.out.dom = σ₂.out.dom :=
  proof_kl_out_B h hρ

theorem kl_frel {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) :
    ∃ ρ₁ : Cfg 𝔸 S W Fml Y, PRel (Cont d) NoRes v.2.1 ρ₁ ∧ Split u.2.1 ρ₁ v.2.2.1 ∧
      v.2.2.2.2 = u.2.2 :=
  proof_kl_frel h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem kl_cut {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) {p : RdL M sem E G F c τ Jr}
    (hp : p ∈ Ls) :
    ∃ (ρ₁ ρ B : Cfg 𝔸 S W Fml Y) (gB : Part 𝔸 W Fml),
      ρ₁.pool.dom = p.1.2.2.1.pool.dom ∧ ρ₁.tok = p.1.2.2.1.tok ∧ ρ₁.rest = p.1.2.2.1.rest ∧
      ρ₁.slots = p.1.2.2.1.slots ∧ (∀ g, ρ₁.part g = p.1.2.2.1.part g) ∧
      (∀ a, ρ₁.out.val a = none) ∧ (∀ a, p.1.2.2.1.out.val a = none) ∧
      Split u.2.1 ρ₁ p.1.2.2.2.1 ∧ Split p.1.2.2.2.1 ρ B ∧
      BigJoin (B.part ((Env.liberal M sem E F).part u.2.2)) B.slots gB ∧
      p.2.r.2.1 = p.1.2.2.1 ∧ p.2.r.2.2.1 = ρ ∧
      (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part p.2.r.2.2.2.2 = gB ∧
      ρ.out = FMap.empty ∧ p.1.2.2.2.1.out.dom = u.2.1.out.dom :=
  proof_kl_cut hFr hp

theorem s4EnvLaterOk : S4EnvLaterOk M sem E own G F Jr J sd c τ :=
  proof_s4EnvLaterOk

end

end SSA.V7f394f5c.SC.Pool
