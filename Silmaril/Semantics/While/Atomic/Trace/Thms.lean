module

public import Silmaril.Semantics.While.Atomic.Trace.Defs
public import Silmaril.Semantics.While.Atomic.Thms
public import Silmaril.Semantics.While.Brookes.Thms
public import Silmaril.Semantics.Brookes.Parallel.Thms
import Silmaril.Proofs.Semantics.While.Atomic.Trace.Parallel

/-! # Atomicity and closed completions

The two serial orders exhaust closed outcomes for a fork of two atomic
leaves. A multi-step thread can interleave internally. The byte example
compares two granularities in this trace model. It makes no claim of
adequacy for the separate SPARC pomset semantics. -/

public section

namespace Silmaril.Semantics.While.Atomic.Trace

open Silmaril.Semantics.Brookes

variable {σ : Type*}

/-- Neither totality nor determinism of the individual relations is required. -/
theorem parallel_effect_iff (f g : σ → σ → Prop) (s t : σ) :
    (Command.parallel (While.effect f) (While.effect g)).completes s t () ↔
      (∃ m, f s m ∧ g m t) ∨ (∃ m, g s m ∧ f m t) :=
  Proofs.parallel_effect_iff f g s t

variable {ι V X : Type*}

@[simp] theorem observe_completes_iff (b : BExpr ι V) (s t : Store ι V) (z : Bool) :
    (observe b).completes s t z ↔ t = s ∧ z = test b s :=
  While.test_completes_iff

variable [DecidableEq ι] (extra : X → Store ι V → Store ι V)

@[simp] theorem act_completes_iff (a : Atom ι V X) (s t : Store ι V) :
    (act extra a).completes s t () ↔ t = step extra a s :=
  While.effect_completes_iff

/-- Inclusion preserves the whole open behavior, hence also every closed completion. -/
@[simp] theorem denote_toPar (p : Program ι V X) :
    denotePar extra p.toPar = denote extra p :=
  While.Brookes.denotePar_toPar (act extra) observe p

theorem parallel_atoms_iff (a b : Atom ι V X) (s t : Store ι V) :
    (denotePar extra (.par (.atom a) (.atom b))).completes s t () ↔
      t = step extra b (step extra a s) ∨ t = step extra a (step extra b s) :=
  Proofs.parallel_atoms_iff extra a b s t

/-- Exact final store for every starting byte, including wraparound. -/
theorem increments_iff (x : ι) (s t : Store ι UInt8) :
    (denotePar Empty.elim (increments x)).completes s t () ↔
      t = Function.update s x (s x + 2) :=
  Proofs.increments_iff x s t

/-- In isolation, the split and whole increments have identical closed observations. -/
theorem split_iff_atomic (x : ι) (s t : Store ι UInt8) :
    (splitIncrement x).completes s t () ↔ (act Empty.elim (increment x)).completes s t () := by
  simp [splitIncrement, Behavior.bind_completes_iff, Behavior.atomic_completes_iff,
    While.effect_completes_iff, increment, step, assign, value]

/-- Both reads can precede both writes. Atomic increments exclude this outcome. -/
theorem lost_update (x : ι) (s : Store ι UInt8) :
    let t := Function.update s x (s x + 1)
    (Command.parallel (splitIncrement x) (splitIncrement x)).completes s t () ∧
      ¬ (denotePar Empty.elim (increments x)).completes s t () :=
  Proofs.lost_update x s

end Silmaril.Semantics.While.Atomic.Trace
