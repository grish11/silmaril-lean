module

public import Silmaril.SSA.RALockTranslation.Source.Thms

/-! Composition of heap triples with private retired locations in Neel
Krishnaswami's RA resource model. Uses the existing RARawTriples lowering.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)]
  {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t : Finset A}

/-- Additional owned histories whose last payload is zero. Their previous
messages, including pointers, can still affect freshness. -/
def zeros (A : Type) : Set (Heap A) := {h | ∀ x, h.val x = none ∨ h.val x = some (.num 0)}

end SSA.RALockTranslation
