module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Parse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Inverse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.CoreCheck
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.TargetCheck
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Resolve

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
theorem lowered {p m} (h : Admitted p m) : Lowered p m := by
  obtain ⟨bs, post, l, g, rfl⟩ := h
  obtain ⟨x, ts, hx, ht, hl⟩ := lower g post l
  have hr := resolve ht hx
  have cd : Lower.customDescriptorsOn (moduleAST bs post l) {} = false := by cbv
  have hv : Pipeline.validate false (output p x ts) = .ok () := by
    simp [Pipeline.validate, GuardedLoops.output, checked p]
  refine ⟨x, ts, hx, ht, hl, hr, ?_⟩
  unfold Pipeline.toOutput
  rw [show Pipeline.moduleOptions {} = {} from rfl, show Pipeline.resolveOptions {} = {} from rfl]
  simp [hl, hr, cd, hv, Except.mapError, bind, Except.bind]
  rfl

theorem complete {p m} (h : Admitted p m) (hf : Fits p) : Compiled p m := by
  have low := lowered h
  have hp := project p hf
  have ok := validated p hf
  refine ⟨low, hp, ?_, ok, Silmaril.Wasm.Validation.validate_sound ok, (inverse ..).mpr ⟨hf, rfl⟩⟩
  obtain ⟨_, _, _, _, hl, hr, _⟩ := low
  simp [RoundTrip.compileCore, hl, hr, GuardedLoops.output, hp, bind, Except.bind]
  rfl

theorem admitted (c : Silmaril.Wasm.Module) (p : Plan) (hf : Fits p) :
    inverse? c = some p ↔ ∃ m, Admitted p m ∧ RoundTrip.compileCore m = .ok c := by
  constructor
  · intro h
    obtain ⟨_, rfl⟩ := (inverse ..).mp h
    obtain ⟨m, f⟩ := parsed p
    exact ⟨m, f.admitted, (complete f.admitted hf).compileCore⟩
  · rintro ⟨m, h, eq⟩
    have g := complete h hf
    rw [g.compileCore] at eq
    exact (Except.ok.inj eq) ▸ g.recover

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
