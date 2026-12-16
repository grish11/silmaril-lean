module

public import Silmaril.SSA.SeparationComparison.Reachable.Defs
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Backed
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Current
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Publish
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Part
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Context
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Setup
import Silmaril.Proofs.SSA.SeparationComparison.Reachable.Program

/-! Reachable release/acquire executions and exact heap equations for
Neel Krishnaswami's *ssa-v2*, parallel §§9.2–9.6. New Silmaril proofs.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Reachable
open Nom Machine RA SepAlg HeapLaws Silmaril.SSA.RARawTriples

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

section Backed

variable {h k : WStore A V} {c d : Tree (raSig A V).R X} {B : Finset A}

/-- A step of any supported RA node preserves the histories backing all positive views. -/
theorem backed_step (init : Backed h.val) (st : (raW A V).Step c h B d k) : Backed k.val :=
  Proofs.backed_step init st

/-- Every finite run preserves backing, even across allocation and view collection. -/
theorem backed_reaches (init : Backed h.val) (r : (raW A V).Reaches c h d k) : Backed k.val :=
  Proofs.backed_reaches init r

omit [Infinite A] in
/-- Initially all private and published timestamps are zero. -/
theorem backed_initial (D : Finset A) (p : Heap A) : Backed (start D p).val :=
  Proofs.backed_initial D p

end Backed

section Current

variable {τ x : A} {h g w : WStore A (Val A)} {H : Hist A (Val A)} {U P : View A} {v : Val A}

/-- With local currency in a backed whole, exact read depends only on the peer histories. -/
theorem peer_iff (j : Join h g w) (init : Backed w.val) (cur : Current h.val τ)
    (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (msg : H.msg (U.ts x) = some (v, P)) :
    ExactRead x v U H ↔ ∀ y K, g.val.val y = some (.hist K) → P.ts y ≤ U.ts y :=
  Proofs.peer_iff j init cur key hist msg

/-- Global currency on a reachable store gives fixed and moving agreement on every part owning the two keys. -/
theorem reachable_read {D : Finset A} {p : Heap A} {c d : Tree (raSig A (Val A)).R X}
    (run : (raW A (Val A)).Reaches c (start D p) d w) (j : Join h g w) (cur : Current w.val τ)
    (key : h.val.val τ = some (.view U)) (hist : h.val.val x = some (.hist H))
    (msg : H.msg (U.ts x) = some (v, P)) :
    (raW A (Val A)).Agree (lower τ (read x)) (Tree.ret v) {h} ∧
      (raW A (Val A)).AgreeAlong (lower τ (read x)) (Tree.ret v) h :=
  Proofs.reachable_read run j cur key hist msg

end Current

section Publish

variable {τ ρ x y : A} {v : Val A} {w : WStore A (Val A)} {B : Finset A}

/-- Every exit of the initialized publication prefix has the stated histories. -/
theorem publish_shape (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y)
    (e : (raW A (Val A)).Exits (publish ρ y v) (seed τ ρ y) B x w) : Published τ y x v w :=
  Proofs.publish_shape tr ty ry e

/-- Publication from zero initialization exits with a fresh name. -/
theorem publish_exists (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y) (v : Val A) :
    ∃ x w, (raW A (Val A)).Exits (publish ρ y v) (seed τ ρ y) {x} x w :=
  Proofs.publish_exists tr ty ry v

/-- Every initialized publication exit separates all six equations both on the current single-cell part and on the stale whole. -/
theorem six_reachable (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y)
    (e : (raW A (Val A)).Exits (publish ρ y v) (seed τ ρ y) B x w) :
    let M := raW A (Val A)
    ¬ Current w.val τ ∧ ∃ h g, Join h g w ∧ SC h.val τ (Heap.single x v).val ∧
      ∀ z : WStore A (Val A), z = h ∨ z = w →
        M.out (lower τ (read x)) z ≠ M.out (Tree.ret v) z ∧
        M.out (lower τ (write x v)) z ≠ M.out (Tree.ret Tick.tick) z ∧
        ∀ b c : Val A,
          M.out (lower τ ((write x b).bind fun _ => write x c)) z ≠ M.out (lower τ (write x c)) z ∧
          M.out (lower τ ((write x b).bind fun _ => free x)) z ≠ M.out (lower τ (free x)) z ∧
          M.out (lower τ (allocWrite b c)) z ≠ M.out (lower τ (alloc c)) z ∧
          M.out (lower τ ((alloc b).bind free)) z ≠ M.out (Tree.ret Tick.tick) z :=
  Proofs.six_reachable tr ty ry e

/-- Acquiring the allocated message forces a later read of the peer cell to return 1. Omitting it also permits 0. -/
theorem context_values (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y) (v : Val A) (acq : Bool) (b : Val A) :
    (∃ B w, (raW A (Val A)).Exits ((publish ρ y v).bind (probe τ y acq)) (seed τ ρ y) B b w) ↔
      b = .num 1 ∨ (acq = false ∧ b = .num 0) :=
  Proofs.context_values tr ty ry v acq b

/-- The complete program is free of reachable faults and divergence in both variants. -/
theorem context_safe (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y) (v : Val A) (acq : Bool) :
    let M := raW A (Val A)
    let c := (publish ρ y v).bind (probe τ y acq)
    ¬ M.Faults c (seed τ ρ y) ∧ ¬ M.Diverges c (seed τ ρ y) :=
  Proofs.context_safe tr ty ry v acq

/-- Deleting the unused acquire introduces a result even after quotienting by fresh names. -/
theorem context_not_refAt (tr : τ ≠ ρ) (ty : τ ≠ y) (ry : ρ ≠ y) (v : Val A) :
    ¬ (raW A (Val A)).RefAt ((publish ρ y v).bind (probe τ y false))
      ((publish ρ y v).bind (probe τ y true)) (seed τ ρ y) :=
  Proofs.context_not_refAt tr ty ry v

/-- A fresh allocation and view copy realize the two-key seed from one view on the empty heap. -/
theorem setup_exists (τ : A) (D : Finset A) :
    ∃ y ρ, τ ≠ ρ ∧ τ ≠ y ∧ ρ ≠ y ∧ Disjoint ({y, ρ} : Finset A) D ∧
      (raW A (Val A)).Exits (setup τ) (start {τ} Heap.empty) {y, ρ} (y, ρ) (seed τ ρ y) :=
  Proofs.setup_exists τ D

/-- Both programs reach exactly the same publication exit, which satisfies `six_reachable`. -/
theorem program_reaches (τ : A) (v : Val A) :
    let M := raW A (Val A)
    ∃ y ρ x w, τ ≠ ρ ∧ τ ≠ y ∧ ρ ≠ y ∧
      M.Exits (publish ρ y v) (seed τ ρ y) {x} x w ∧
      ∀ acq, M.Reaches (program τ v acq) (start {τ} Heap.empty) (probe τ y acq x) w :=
  Proofs.program_reaches τ v

/-- From one view and an empty heap the acquire forces 1. Without it 0 is also possible. -/
theorem program_values (τ : A) (v : Val A) (acq : Bool) (b : Val A) :
    (∃ B w, (raW A (Val A)).Exits (program τ v acq) (start {τ} Heap.empty) B b w) ↔
      b = .num 1 ∨ (acq = false ∧ b = .num 0) :=
  Proofs.program_values τ v acq b

/-- Neither fixed schedule from the empty heap faults or diverges. -/
theorem program_safe (τ : A) (v : Val A) (acq : Bool) :
    let M := raW A (Val A)
    ¬ M.Faults (program τ v acq) (start {τ} Heap.empty) ∧
      ¬ M.Diverges (program τ v acq) (start {τ} Heap.empty) :=
  Proofs.program_safe τ v acq

/-- Omitting the acquire fails exact refinement even when the peer and both locations are bound. -/
theorem program_not_refAt (τ : A) (v : Val A) :
    ¬ (raW A (Val A)).RefAt (program τ v false) (program τ v true) (start {τ} Heap.empty) :=
  Proofs.program_not_refAt τ v

end Publish

end SSA.SeparationComparison.Reachable
