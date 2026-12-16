module

public import Silmaril.SSA.RALockTranslation.Aware.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms
import Silmaril.Proofs.SSA.RALockTranslation.Forget

/-! From Neel Krishnaswami's unrestricted heap threads to the
known-name machine. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (trackedSig A).R X} {s t K D : Finset A} {alloc : Bool}

omit [Infinite A] [Nominal A X] in
theorem plain_body (b : Tree (heapSig A).R X) : plain (trackedBody b) = embed A (Heap A) One b :=
  Proofs.plain_body b

omit [Infinite A] [Nominal A X] in
theorem plain_section (b : Tree (heapSig A).R X) (F : Fam A Unit (Heap A)) :
    plain (trackedSection F b) = heapSection F b :=
  Proofs.plain_section b F

/-- Projection of arbitrary `withKnown` steps into unrestricted
steps. Allocation and hidden names can occur together. -/
theorem plain_implies_tracked (ha : Acts (TAct One (heapMachine A)) (plain c))
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple (plain c) P Q) :
    (tracked A).Triple c (kn P) (knPost Q) :=
  Proofs.plain_implies_tracked ha hs ht tr

/-- Exact agreement on supported partial contracts under either
coverage condition, including loops and unbalanced transfers. -/
theorem covered_iff (ha : Acts (coveredAct alloc D) c) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (tracked A).Triple c (kn P) (knPost Q) ↔ (heapThreads A).Triple (plain c) P Q :=
  Proofs.covered_iff ha hs ht

end SSA.RALockTranslation
