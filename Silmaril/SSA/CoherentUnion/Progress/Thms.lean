module

public import Silmaril.SSA.CoherentUnion.Progress.Defs
import Silmaril.Proofs.SSA.CoherentUnion.Progress

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §4 (O1)(c) at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.CoherentUnion

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {O : Finset ℕ}

variable {f pf : Part A W F} {Q : PostT A W F X} {t : A}

variable {K : Finset A} {E : Env A W F X} [MulAction (FinPerm A) E.Q]
  {T : Tbl A W F} {q q' : E.Q}

/-- A ceiling-zero total proof on a larger part excludes a deadlock
before the principal return on a smaller part. Appending bottom tests
this even in the presence of children. The frame adds no base state
and must compose wherever the observer's part does. -/
theorem progress (h0 : ∀ a w, M.step a w ≠ some ∅)
    (total : M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D c pf 0 O)
    (jp : Join p f pf) (hf : f.1 = emp)
    (compat : ∀ s r, (∃ w, Join r (E.part s) w) → ∃ w, Join r f w)
    (valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (beforeReturn c) p)
    (sub : D ⊆ K) (st : Start E K T t p none q)
    (fit : Fits sem (Cfg.one T t (beforeReturn c) p none) (E.part q)) :
    ¬ StuckAt M sem E K (Cfg.one T t (beforeReturn c) p none) q q' :=
  Proofs.progress h0 total jp hf compat valid sub st fit

/-- Sequencing with bottom is monotone for the five-observation run order. -/
theorem beforeReturn_mono (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    {b : Tree (thrSigF A F S).R X} (h : LeRet M sem D c b p) :
    LeRet M sem D (beforeReturn c) (beforeReturn b) p :=
  Proofs.beforeReturn_mono hw hm he hi hs h

end SSA.Pool.CoherentUnion
