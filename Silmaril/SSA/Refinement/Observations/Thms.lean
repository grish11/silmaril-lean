module

public import Silmaril.SSA.Refinement.Observations.Defs
import Silmaril.Proofs.SSA.Refinement.Observations.Basic
import Silmaril.Proofs.SSA.Refinement.Observations.Replace

/-!
# Open-pool refinement with extra tests

Independent results on Neel Krishnaswami’s *ssa-v2*, `notes/concurrent/refinement.md`
§§4.1–4.2 and 4.5(ii), revision `a2ebf544f396e3308a97fe978015623e04822480`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Observations

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {σ : Cfg A S W F X} {T : Tbl A W F} {t : A} {o : Option F} {x : X}

theorem Order.refl (h : M.SafeDRev sem (fun _ => Set.univ) Sp s c p) :
    Order M sem tests Sp s c c p :=
  ⟨LeSRev.refl h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx => hx⟩

theorem Order.trans {c'' : Tree (thrSigF A F S).R X}
    (h : Order M sem tests Sp s c c' p) (k : Order M sem tests Sp s c' c'' p) :
    Order M sem tests Sp s c c'' p :=
  Proofs.trans h k

/-- With no tests the order is exactly the original four observations on the revised domain. -/
theorem empty_iff : Order M sem ∅ Sp s c c' p ↔ LeSRev M sem Sp s c c' p :=
  ⟨Order.base, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ _ _ _ hp => False.elim hp⟩⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- The test proposed in §4.1 satisfies both hypotheses. -/
theorem dead_laws : Factors ({dead} : Set (Test A S W F X)) ∧
    Separates ({dead} : Set (Test A S W F X)) :=
  Proofs.dead_laws

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- Tests of the shared table at dead states also satisfy both hypotheses. -/
theorem table_laws : Factors (byTable : Set (Test A S W F X)) ∧
    Separates (byTable : Set (Test A S W F X)) :=
  Proofs.table_laws

/-- P3 for every test family admitting a pullback along a split. -/
theorem Order.replace (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
    (hf : Factors tests) (h : Order M sem tests Sp s c c' p)
    (hd : s ⊆ D) (ht : σ.pool.val t = some (c, p))
    (hk : Known E D σ q) (hg : GoodRev M sem D σ (E.part q))
    (ho : StopOk sem Sp (σ.tok.val t)) :
    PoolOrder M sem tests E D σ (σ.setThr t c' p) q :=
  Proofs.replace hW hM hE hI hsem hf h hd ht hk hg ho

end SSA.Refinement.Observations
