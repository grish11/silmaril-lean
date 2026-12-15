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

theorem production {p m} (a : Member p m) :
    ∃ nm x ts, Printed [nm] GuardedLoops.Slots.start x p ts ∧
      Lower.lowerModule m = .ok (printedModule p nm x ts) ∧
      Resolve.module_ {} (printedModule p nm x ts) = .ok (resolved p nm x ts) ∧
      Pipeline.toOutput {} m = .ok (resolved p nm x ts) := by
  obtain ⟨nm, bs, post, l, g, rfl⟩ := a
  obtain ⟨x, ts, hx, ht, hl⟩ := lowerTree g post l
  have hr := resolveTree ht hx
  have cd : Lower.customDescriptorsOn (located nm bs post l) {} = false := by cbv
  have hv : Pipeline.validate false (resolved p nm x ts) = .ok () := by
    simp [Pipeline.validate, resolved, checked p (scopedArm g)]
  refine ⟨nm, x, ts, ht, hl, hr, ?_⟩
  unfold Pipeline.toOutput
  rw [show Pipeline.moduleOptions {} = {} from rfl, show Pipeline.resolveOptions {} = {} from rfl]
  simp [hl, hr, cd, hv, Except.mapError, bind, Except.bind]
  rfl

theorem toOutput {p m} (a : Member p m) :
    ∃ t o, Lower.lowerModule m = .ok t ∧ Resolve.module_ {} t = .ok o ∧
      Pipeline.toOutput {} m = .ok o ∧ o.payload = payload p := by
  obtain ⟨_, _, _, _, hl, hr, out⟩ := production a
  exact ⟨_, _, hl, hr, out, rfl⟩

theorem compileTree {p m} (a : Member p m) (hf : Limits p) : Certified p m := by
  have low := toOutput a
  have hp := projection p hf
  have g : Scoped 1 p := by obtain ⟨_, _, _, _, s, _⟩ := a; exact scopedArm s
  have ok := validated p g hf
  refine ⟨low, hp, ?_, ok, Silmaril.Wasm.Validation.validate_sound ok, (exactCore ..).mpr ⟨g, hf, rfl⟩⟩
  obtain ⟨_, _, hl, hr, _, eq⟩ := low
  simp [RoundTrip.compileCore, hl, hr, eq, hp, bind, Except.bind]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
