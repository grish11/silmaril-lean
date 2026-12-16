module

public import Silmaril.SSA.RALockTranslation.Reacquire.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Reacquire

/-! A private deallocation and a guarded read across two sections in
Neel Krishnaswami's heap and RA thread models. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

/-- The second section gets the guarded value, keeping its private
zero histories. Fits and disjoint domains are enforced by separation. -/
theorem free_then_read (l τ x y : A) (h : Heap A) (u v : Val A) (hy : h.val y = some v) :
    (raLockM A (Val A) One).Thread (Registered (fixedRegistry l h)) (freeThenRead l τ x y h)
      (pre τ (star {Heap.single x u} (zeros A))) (result (starPost (readBack v) (zeros A))) :=
  Proofs.free_then_read l τ x y h u v hy

/-- Both clients regain the same guarded value under every interleaving. -/
theorem parallel_reacquire (l τ ρ x z y : A) (h : Heap A) (u b v : Val A) (hy : h.val y = some v) :
    let g := fixedRegistry l h
    let Q := result (starPost (readBack v) (zeros A))
    (lockMachine g.locks).Triple
      (g.sched.inter (freeThenRead l τ x y h) (freeThenRead l ρ z y h))
      (star (up Unit (star (pre τ (star {Heap.single x u} (zeros A)))
        (pre ρ (star {Heap.single z b} (zeros A))))) (LockInv g.locks))
      (starPost (upPost Unit (parPost A Q Q)) (LockInv g.locks)) :=
  Proofs.parallel_reacquire l τ ρ x z y h u b v hy

/-- Initialize both private heaps and one free lock with zero views.
Only keys must be disjoint. Stored pointers can name the other parts. -/
theorem parallel_initial {L Srt : Type} {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
    (g : Registry A L El) (i : L) (τ ρ : A) {P T : Set (Heap A)} {p q k : Heap A}
    (hp : p ∈ P) (hq : q ∈ T) (hk : k ∈ guard (g.inv i))
    (ht : p.val τ = none) (hr : q.val ρ = none) (hl : k.val (g.key i) = none)
    (hpair : Disjoint (insert τ p.dom) (insert ρ q.dom))
    (hall : Disjoint ({τ, ρ} ∪ (p.union q).dom) (insert (g.key i) k.dom)) :
    ∃ w, (w, Free.some {i}) ∈ star (up L (star (pre τ P) (pre ρ T))) (LockInv g.locks) :=
  Proofs.parallel_initial g i τ ρ hp hq hk ht hr hl hpair hall

end SSA.RALockTranslation
