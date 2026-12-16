module

public import Silmaril.SSA.SeparationComparison.HeapLaws.Defs
import Silmaril.Proofs.SSA.SeparationComparison.HeapLaws.Writes

/-! The six heap equations at exact RA stores, parallel §§9.3, 9.6 of
Neel Krishnaswami's *ssa-v2*. New Silmaril results for the heap lowering.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.HeapLaws
open Nom Machine RA Silmaril.SSA.RARawTriples Silmaril.SSA.RAMovingFrame

variable {A : Type} [DecidableEq A] [Infinite A]
  {τ x : A} {h : WStore A (Val A)} {U : View A} {H : Hist A (Val A)}

/-- Even storing the same value cannot refine doing nothing. -/
theorem write_same (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (v : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (write x v)) (Tree.ret Tick.tick) h :=
  Proofs.write_same key hist v

/-- On a current history deleting the first of two writes fails exact refinement. -/
theorem write_write (cur : AtLast h.val τ x) (b v : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (write x v))
      (lower τ ((write x b).bind fun _ => write x v)) h :=
  Proofs.write_write cur b v

/-- Logical free also publishes a message. A prior write cannot be erased. -/
theorem write_free (cur : AtLast h.val τ x) (b : Val A) :
    ¬ (raW A (Val A)).RefAt (lower τ (free x))
      (lower τ ((write x b).bind fun _ => free x)) h :=
  Proofs.write_free cur b

end SSA.SeparationComparison.HeapLaws
