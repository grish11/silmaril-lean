module

public import Silmaril.SSA.RALockTranslation.Aware.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Aware

/-! Relating entire §8.8 heap threads to Neel Krishnaswami's §8.7
take and exhale actions. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (trackedSig A).R X} {s t K D : Finset A} {alloc : Bool}

omit [Infinite A] in
theorem supports_plain (hs : Supports (↑s : Set A) c) : Supports (↑s : Set A) (plain c) :=
  Proofs.supports_plain hs

/-- Recover the unrestricted triple from one sufficiently informed
initial knowledge set per private heap. -/
theorem covered_elim (ha : Acts (coveredAct alloc D) c) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q)
    (hk : ∀ p ∈ P, ∃ K, D ⊆ K ∧ (alloc = false → s ∪ t ∪ supp p ⊆ K) ∧
      (tracked A).Triple c {(p, Kn.some K)} (knPost Q)) :
    (heapThreads A).Triple (plain c) P Q :=
  Proofs.covered_elim ha hs ht hk

/-- In particular, checking all initial known sets suffices. -/
theorem covered_all (ha : Acts (coveredAct alloc D) c) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (tr : (tracked A).Triple c (kn P) (knPost Q)) :
    (heapThreads A).Triple (plain c) P Q :=
  Proofs.covered_all ha hs ht tr

/-- Compile a whole known-name contract into the fixed-key RA
protocol. The target preserves the observation of the reply and
heap. Its state has no knowledge component. -/
theorem covered_plan {L Srt : Type} [DecidableEq L] {El : Srt → Type} [∀ i, Nominal A (El i)]
    {g : Registry A L El} {τ : A} {r : Bool} {held : Finset L} {out : X → Finset L}
    {d : Tree (raLockSig A (Val A) El).R X} {u : Finset A}
    (ha : Acts (coveredAct alloc D) c) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (plan : Plan g τ r held out (plain c) d)
    (hr : FunSupports (↑u : Set A) (fun x => reserves g (out x)))
    (tr : (tracked A).Triple c (kn P) (knPost Q)) :
    (raLockM A (Val A) El).Thread (Registered g) d (carry g τ r P held) (carried g τ r Q out) :=
  Proofs.covered_plan ha hs ht plan hr tr

omit [Nominal A X] in
/-- The unrestricted thread obeys the pinned action discipline. -/
theorem covered_plain (ha : Acts (coveredAct alloc D) c) : Acts (TAct One (heapMachine A)) (plain c) :=
  Proofs.covered_plain ha

end SSA.RALockTranslation
