module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Engine.Thms

/-! # Instantiation, the projected world and registration -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

open Core Numerics

variable {H : Type} {base addr : Nat} {s : Store H}

/-- Actual binaries for the two-page sieve, with either import mode. -/
theorem sieve_pair (P : Profile) (host : HostSemantics H) (s : Store H) (reg : Bool) :
    ∃ dev eng, emit 20001 = .ok dev ∧ Module.emit .growing table reg = .ok eng ∧
      ∃! out, Prepare P host s dev eng out := by
  obtain ⟨dev, eng, hd, he⟩ := growing_pair (n := 20001) (by unfold valid; decide) reg
  exact ⟨dev, eng, hd, he, prepare_unique P host s hd he⟩

example : view 16385 addr s 16385 = 0 ∧ (step 16385 (view 16385 addr s) (.fetch 16385)).2 = none :=
  ⟨view_outside s (by decide), rfl⟩

example (h : invariant 16385 base addr s) (v : Cell) (vm : ModuleInst) :
    view 16385 addr (Register.installed (post 16385 addr s (.store v 16384)) vm 2) 16384 = v := by
  rw [view_initialize, view_post h]
  rfl

example (h : invariant 16385 base addr s) (v : Cell) :
    view 16385 addr (post 16385 addr s (.store v 0x40000000)) = view 16385 addr s := by
  rw [view_post h]
  rfl

example (d : State) : ¬ ∃ d' r, provider 16385 d 1 [0] d' r := by
  rw [provider_domain]
  simp [table, words, Word.descriptor]

example (d : State) (v : Cell) : provider 16385 d 1 [v, 16385] d .trap :=
  ⟨.store v 16385, rfl, rfl, rfl, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Device
