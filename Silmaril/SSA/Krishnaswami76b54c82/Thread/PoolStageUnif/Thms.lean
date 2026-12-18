module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStage.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageUnif

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageUnif
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt.start)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem LBdry.start (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {D : Finset 𝔸}
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q))
    {a : A} {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q}
    (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D)
    (hK : Start E D T t p o q) (hSp : StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) o)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c' (τ a)) p o) (E.part q)) :
    LBdry M sem E F D (Machine.namesPost J₀) c' τ
      (D, Cfg.one T t (Tree.dagger c' (τ a)) p o, q) D T t a p o
      (LibSt.start S Y (E.part q) q) :=
  LBdry.proof_start H hFeq hsd ha hm hK hSp hF

theorem unif_infs_of_stage (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hS : StageInfOk M sem J₀ J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D D₁ : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hSp : StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) o)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D₁ (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D₁ (Cfg.one T t (Tree.dagger c' (τ a)) p o) q :=
  proof_unif_infs_of_stage H hJ₀ hS hle hsd ha hm hD hK hSp hF hi

end

end SSA.V76b54c82.SC.Pool

namespace SSA.V76b54c82.Sys

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Sys
open _root_.SSA.Sys (Div)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Div.live_or_bot {St : Type*} {S : Sys St} {s : St} (h : S.Div s) :
    (SSA.V6807f849.Sys.live S).Inf s ∨ ∃ s', S.Reach s s' ∧ S.bot s' :=
  Div.proof_live_or_bot h

end

end SSA.V76b54c82.Sys

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem unif_divAt_of_stage (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hS : StageDivOk M sem J₀ J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D D₁ : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    {q : E.Q} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hSp : StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) o)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (q' : E.Q) (hd : DivAt M sem E D₁ (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D₁ (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q' :=
  proof_unif_divAt_of_stage H hJ₀ hS hle hsd ha hm hD hK hSp hF q' hd

theorem LeRet.unif_runs_of_stage (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hSI : StageInfOk M sem J₀ J' sd c c' τ) (hSD : StageDivOk M sem J₀ J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  LeRet.proof_unif_runs_of_stage H hJ₀ hSI hSD hle hsd ha hm

theorem EquivRet.unif_runs_of_stage (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hSI : StageInfOk M sem J₀ J' sd c c' τ) (hSD : StageDivOk M sem J₀ J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    EquivRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  EquivRet.proof_unif_runs_of_stage H hJ₀ hSI hSD hle hsd ha hm

end

end SSA.V76b54c82.SC.Pool
