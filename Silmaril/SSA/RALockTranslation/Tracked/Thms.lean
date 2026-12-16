module

public import Silmaril.SSA.RALockTranslation.Tracked.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Tracked

/-! Transfer from Neel Krishnaswami's local §8.8 reading with retained
knowledge. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t D K : Finset A}

/-- A local triple for *every* initial finite known set entails the
ordinary separated body triple. No support bound on names in a guard heap. -/
theorem tracked_elim (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q)
    (tr : (tracked A).Triple (trackedSection F c) (kn P) (knPost Q)) :
    (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) :=
  Proofs.tracked_elim hf hs ht tr

/-- Convert the §8.8 premise to the §8.7 premise used by either translation. -/
theorem untrack_section (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q)
    (tr : (tracked A).Triple (trackedSection F c) (kn P) (knPost Q)) :
    (heapThreads A).Triple (heapSection F c) P Q :=
  Proofs.untrack_section hf hs ht tr

end SSA.RALockTranslation
