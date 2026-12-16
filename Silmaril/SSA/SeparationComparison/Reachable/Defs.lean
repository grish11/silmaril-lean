module

public import Silmaril.SSA.SeparationComparison.HeapLaws.Thms

/-! Initialization and views in Neel Krishnaswami's *ssa-v2*,
parallel §§9.2–9.6. New Silmaril definitions on the pinned machine.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.SeparationComparison.Reachable
open Nom RA Silmaril.SSA.RARawTriples

variable {A V : Type}

/-- Every positive coordinate of a private or published view refers to a history
present in the store. This is a property of the whole and may fail on a part. -/
def Backed (w : Store A V) : Prop :=
  ∀ a c U, w.val a = some c → c.HasView U → ∀ x, U.ts x ≠ 0 → ∃ H, w.val x = some (.hist H)

/-- Equip the existing heap initialization with its well-formedness proof. -/
def start [DecidableEq A] (D : Finset A) (p : Heap A) : WStore A (Val A) :=
  ⟨initial D p, initial_wf D p⟩

/-- The peer writes 1 to the old cell and allocates a new cell. -/
noncomputable def publish (ρ y : A) (v : Val A) : Tree (raSig A (Val A)).R A :=
  lower ρ ((HeapLaws.write y (.num 1)).bind fun _ => HeapLaws.alloc v)

/-- Read the old cell, with or without first acquiring the fresh cell. -/
noncomputable def probe (τ y : A) (acquire : Bool) (x : A) : Tree (raSig A (Val A)).R (Val A) :=
  lower τ (if acquire then (HeapLaws.read x).bind fun _ => HeapLaws.read y else HeapLaws.read y)

/-- The two initialized views share the initial location at timestamp zero. -/
def seed [DecidableEq A] (τ ρ y : A) : WStore A (Val A) :=
  start {τ, ρ} (Heap.single y (.num 0))

/-- The reader still has a zero view. The message at the fresh key carries
the timestamp of the second message at the peer's location. -/
def Published [DecidableEq A] (τ y x : A) (v : Val A) (w : WStore A (Val A)) : Prop :=
  x ≠ y ∧ ∃ t : ℕ, 0 < t ∧
    let P := View.zero.set y t
    w.val.val τ = some (.view View.zero) ∧
    w.val.val x = some (.hist (Hist.empty.add 0 (v, P))) ∧
    w.val.val y = some (.hist ((Hist.empty.add 0 (.num 0, View.zero)).add t (.num 1, P)))

/-- Allocate the old location and copy the initial view to a fresh peer key.
The pair records the location first and the peer second. -/
noncomputable def setup (τ : A) : Tree (raSig A (Val A)).R (A × A) :=
  Machine.two (⟨.alloc, (τ, .num 0)⟩ : (raSig A (Val A)).Act) ⟨.fork, τ⟩ Prod.mk

/-- A fixed schedule from one view, with both locations and the peer key bound.
The raw fork copies a view. It is not a thread-pool spawn. -/
noncomputable def program (τ : A) (v : Val A) (acq : Bool) : Tree (raSig A (Val A)).R (Val A) :=
  (setup τ).bind fun p => (publish p.2 p.1 v).bind (probe τ p.1 acq)

end SSA.SeparationComparison.Reachable
