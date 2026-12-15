module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Text
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Targets
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Resolve
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Read
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.CheckCore
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.CheckTarget

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

theorem production {p m w} (a : Member p m w) :
    ∃ nm x ts, Printed (w.names nm) GuardedLoops.Slots.start x p ts ∧
      Lower.lowerModule m = .ok (printedModule p nm x ts w) ∧
      Resolve.module_ {} (printedModule p nm x ts w) = .ok (resolved p nm x ts w) ∧
      Pipeline.toOutput {} m = .ok (resolved p nm x ts w) := by
  obtain ⟨nm, bs, post, l, g, rfl⟩ := a
  obtain ⟨x, ts, hx, ht, hl⟩ := lowerTree g post l
  have hr := resolveTree ht hx
  have cd : Lower.customDescriptorsOn (located nm bs post l w) {} = false := by cases w <;> cbv
  have hv : Pipeline.validate false (resolved p nm x ts w) = .ok () := by
    simp [Pipeline.validate, resolved, checked w p (scopeRoot g)]
  refine ⟨nm, x, ts, ht, hl, hr, ?_⟩
  unfold Pipeline.toOutput
  rw [show Pipeline.moduleOptions {} = {} from rfl, show Pipeline.resolveOptions {} = {} from rfl]
  simp [hl, hr, cd, hv, Except.mapError, bind, Except.bind]
  rfl

theorem toOutput {p m w} (a : Member p m w) :
    ∃ t o, Lower.lowerModule m = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      Pipeline.toOutput {} m = .ok o ∧ o.payload = payload p w := by
  obtain ⟨_, _, _, _, hl, hr, out⟩ := production a
  exact ⟨_, _, hl, hr, out, rfl⟩

theorem compileTree {p m w} (a : Member p m w) (hf : Limits p) : Certified p m w := by
  have low := toOutput a
  have hp := projection w p hf
  have g : Scoped w.arity p := by obtain ⟨_, _, _, _, s, _⟩ := a; exact scopeRoot s
  have ok := validated w p g hf
  refine ⟨low, hp, ?_, ok, Silmaril.Wasm.Validation.validate_sound ok, ((selects ..).trans (exactRoot ..)).mpr ⟨g, hf, rfl⟩⟩
  obtain ⟨_, _, hl, hr, _, eq⟩ := low
  simp [RoundTrip.compileCore, hl, hr, eq, hp, bind, Except.bind]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
