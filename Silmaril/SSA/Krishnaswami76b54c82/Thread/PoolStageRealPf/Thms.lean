module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageBackPf.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwd.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageRealPf

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageRealPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A} {p : Part 𝔸 W Fml} {ot : Option Fml}
  {o : LibSt 𝔸 S W Fml Y E.Q} {m : ℕ}

theorem srp_okRounds (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hF : LFirst M sem E F G D T t p ot o) (hm : (a, p) ∈ Machine.namesPost J₀ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hsdG : sd ⊆ G)
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hr : (sys M sem (Env.goOn M sem E F (Tree.go c))).Reach
      (D, Cfg.one T t (Tree.rounds c (m + 1) a) p ot,
        (idleRest, (Env.liberal M sem E F).part o, o)) r) :
    OkAt M sem (fun D => sumPost Set.univ (Machine.namesPost J₀ D)) (fun _ => ∅) t r.1 r.2.1 :=
  proof_srp_okRounds H hFeq hF hm ha hsdG hr

theorem srp_okMerged (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hF : LFirst M sem E F G D T t p ot o) (hm : (a, p) ∈ Machine.namesPost J₀ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hsdG : sd ⊆ G)
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hr : (sys M sem (Env.goOn M sem E F (Tree.go c))).Reach
      (D, Cfg.one T t (Tree.rounds c (m + 1) a) p ot,
        (idleRest, (Env.liberal M sem E F).part o, o)) r) :
    ∃ u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × (Env.liberal M sem E F).Q,
      OkAt M sem (fun _ => (Set.univ : Set (Y × Part 𝔸 W Fml))) (fun _ => ∅) t u.1 u.2.1 ∧
      BRel sem (Env.liberal M sem E F) (Tree.go c) r u :=
  proof_srp_okMerged H hF hm ha hsdG hr

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem srp_rest_out {E' : SSA.Pool.Env 𝔸 W Fml Y} {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E'.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E'.Q}
    (hok : OkAt M sem (fun _ => (Set.univ : Set (Y × Part 𝔸 W Fml))) (fun _ => ∅) t u.1 u.2.1)
    (hB : BRel sem E' d r u)
    (hst : t ∈ r.2.1.pool.dom ∨ t ∈ r.2.1.out.dom ∨ t ∈ r.2.2.1.pool.dom) :
    r.2.2.1.out = FMap.empty :=
  proof_srp_rest_out hok hB hst

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}

theorem srp_inv_tr {t : 𝔸}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F d).Q}
    (hout : ∀ s x p, r.2.1.out.val s = some (x, p) → s = t)
    (hI : t ∈ r.1 ∧ (r.2.2.1.pool ≠ FMap.empty → t ∉ r.2.1.pool.dom ∪ r.2.1.out.dom))
    (htr : (sys M sem (Env.goOn M sem E F d)).tr r r') :
    t ∈ r'.1 ∧ (r'.2.2.1.pool ≠ FMap.empty → t ∉ r'.2.1.pool.dom ∪ r'.2.1.out.dom) :=
  proof_srp_inv_tr hout hI htr

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem stageRealOk {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    StageRealOk M sem J₀ J' sd c c' τ :=
  proof_stageRealOk

end

end SSA.V76b54c82.SC.Pool
