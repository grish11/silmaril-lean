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

end SSA.SeparationComparison.Reachable
