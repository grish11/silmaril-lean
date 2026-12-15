module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Targets
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Trail
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Read

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

/-- Both kinds of child preserve all outer signatures. Only a wrapper adds a source target. -/
theorem child_targets {α t n} {ls : List (List α)} (s : Targets t n ls) :
    Targets (.bare t) n ([] :: [] :: ls) ∧ Targets (.wrapped t) (n + 1) ([] :: [] :: [] :: ls) :=
  ⟨Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.bareTargets s,
   Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.wrappedTargets s⟩

/-- The first visible binding resolves beyond the generated back edge at depth 1. -/
theorem stack_depth {t ns ls x i} (h : Stack t ns ls) (v : Visible x ns i) :
    ls.idxOf? (some x) = some (t.distance i) ∧ 2 ≤ t.distance i :=
  ⟨Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.stackDepth h v,
   Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.minimum t i⟩

theorem locate_iff (t : Trail) (n d i : Nat) :
    t.locate n d = some i ↔ i < n ∧ d = t.distance i :=
  Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.locateExact t n d i

theorem recognize_at_iff (t : Trail) (c : Slots.Cursor) (h : c.Valid)
    (n : Nat) (ts : List Target.BInstr) (p : Tree) :
    recognizeAt t c n ts = some p ↔ Scoped n p ∧ ts = numericAt t c p :=
  ⟨Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.soundTree c n ts p,
   fun ⟨s, eq⟩ => eq ▸ Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.readsTree p h s⟩

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
