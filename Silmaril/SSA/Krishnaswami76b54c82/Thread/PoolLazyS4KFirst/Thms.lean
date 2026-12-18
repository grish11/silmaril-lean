module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpqB.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFirst.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KFirst

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KFirst
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt RStart)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd olStart resLeast roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem resLeast_smul {Z Zr : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {G : Finset 𝔸}
    {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (htE : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, τz (π • z) = π • τz z)
    (hdE : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, d (π • z) = π • d z)
    (hjE : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z p, Jr z p → Jr (π • z) (π • p))
    (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (z' : Z) (r : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : resLeast G τz d Jr z' r u) :
    resLeast G τz d Jr (π • z') (π • r) (π • u) :=
  proof_resLeast_smul htE hdE hjE π hπ z' r u h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem olStart_start_fit {own : W → Finset 𝔸} {t : 𝔸}
    {s : RStart 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)} {O : OLRd M sem E G F c τ Jr}
    (h0 : OLStartAt t s O) (hF : OLRd.Fwd own O) :
    Start (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F))
      s.D s.T t s.p s.o (olStart M sem G F c τ Jr t s O.sn).1.2.2 ∧
    Fits sem (olStart M sem G F c τ Jr t s O.sn).1.2.1
      ((Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F)).part
        (olStart M sem G F c τ Jr t s O.sn).1.2.2) :=
  proof_olStart_start_fit h0 hF

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem olStartOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) (hsdG : sd ⊆ G) (t : 𝔸)
    (s : RStart 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)) (hGD : G ⊆ s.D)
    (hst : Start (Env.goOn M sem E F (Tree.go c)) s.D s.T t s.p s.o s.rest)
    (hfit : Fits sem (Cfg.one s.T t (c s.x) s.p s.o) s.rest.2.1)
    (hnil : s.rest.1.toTbl = Tbl.nil)
    (hbj : BigJoin (s.rest.1.part ((Env.liberal M sem E F).part s.rest.2.2)) s.rest.1.slots
      s.rest.2.1)
    (hJ : (s.x, s.p) ∈ J s.D)
    (hx : Supports (↑s.D : Set 𝔸) (Tree.ret s.x : Tree (thrSigF 𝔸 Fml S).R A))
    (hSp : StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) s.o) :
    ∃ O : OLRd M sem E G F c τ Jr, OLStartAt t s O ∧
      OLOk M sem own G F c τ Jr t (s, (s.D, Cfg.one s.T t (c s.x) s.p s.o, s.rest)) O :=
  proof_olStartOk H hsdG t s hGD hst hfit hnil hbj hJ hx hSp

theorem s4FirstFrOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    S4FirstFrOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4FirstFrOk

end

end SSA.V76b54c82.SC.Pool
