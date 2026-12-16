module

public import Silmaril.SSA.RALockTranslation.Flow.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Flow

/-! Composition of named transfers on Neel Krishnaswami's heap and
RA thread machines. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L X Y : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [Nominal A X] [Nominal A Y]
  {g : Registry A L El} {τ : A} {r : Bool} {K H : Finset L}
  {out : X → Finset L} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (sourceSig A).R X} {d : Tree (raLockSig A (Val A) El).R X}
  {s t : Finset A}

/-- Only the reservation predicate needs nominal support. Lock
identifiers need no action of the name permutations. -/
theorem supports_carried (hr : FunSupports (↑s : Set A) (fun x => reserves g (out x)))
    (hq : Supports (↑t : Set A) Q) :
    Supports (↑(s ∪ insert τ t) : Set A) (carried g τ r Q out) :=
  Proofs.supports_carried hr hq

/-- Strengthening the heap precondition leaves the reservations fixed. -/
theorem carry_mono {R : Set (Heap A)} (h : P ⊆ R) :
    carry g τ r P K ⊆ carry g τ r R K :=
  Proofs.carry_mono h

/-- The source meets the pinned action discipline on every branch. -/
theorem plan_source (plan : Plan g τ r K out c d) :
    Acts (TAct One (heapMachine A)) c ∧ ∃ u : Finset A, Supports (↑u : Set A) c :=
  Proofs.plan_source plan

omit [Nominal A X] [Nominal A Y] in
/-- Loop exits and back edges carry their corresponding resources. -/
theorem carried_sum (Q : Set (X × Heap A)) (T : Set (Y × Heap A))
    (out : X → Finset L) (next : Y → Finset L) :
    carried g τ r (sumPost Q T) (Sum.elim out next) =
      sumPost (carried g τ r Q out) (carried g τ r T next) :=
  Proofs.carried_sum Q T out next

/-- Transfer one whole semantic triple. No intermediate assertions,
loop invariants or support of the heap precondition are required. -/
theorem plan_thread (plan : Plan g τ r K out c d)
    (hr : FunSupports (↑s : Set A) (fun x => reserves g (out x))) (hq : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple c P Q) :
    (raLockM A (Val A) El).Thread (Registered g) d (carry g τ r P K) (carried g τ r Q out) :=
  Proofs.plan_thread plan hr hq tr

end SSA.RALockTranslation
