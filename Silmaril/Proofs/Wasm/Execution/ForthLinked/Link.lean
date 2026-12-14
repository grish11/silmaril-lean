module

public import Silmaril.Wasm.Execution.ForthLinked.Instance
public import Silmaril.Wasm.Execution.Core.Entry.Defs
import Silmaril.Wasm.Validation.Check.Validate
import Silmaril.Wasm.Verify.Kernel.Defs

/-! Allocation and validation in the shared Core store. -/

public section
namespace Silmaril.Proofs.Wasm.Execution.ForthLinked

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.ForthLinked
open Silmaril.Wasm.Validation Silmaril.Wasm.Numerics

variable {H : Type} (P : Profile) (host : HostSemantics H)

theorem valid : ModuleOk module moduleType :=
  validate?_sound (by kernel_rfl)

theorem example_valid (e : Example) : ModuleOk e.module exampleType := by
  apply validate?_sound
  cases e <;> kernel_rfl

theorem example_instantiate (e : Example) :
    Instantiate P host {} e.module [] ⟨e.store H, {module := exampleInst}, []⟩ := by
  refine ⟨⟨_, _, example_valid e, .nil⟩, ?_, ?_⟩
  · simp [Example.module]
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, .nil, .nil, .nil, rfl, rfl⟩

theorem alloc (s : Store H) (a : Nat) :
    allocModule? s module [.func a] [] [] [] =
      some (linked s a, modInst a s.funcs.length) := by
  rfl

theorem instantiate {s : Store H} {a : Nat} (ha : ExternAddrOk s (.func a) (.func wordType)) :
    Instantiate P host s module [.func a]
      ⟨linked s a, {module := modInst a s.funcs.length}, []⟩ := by
  refine ⟨⟨_, _, valid, .cons ha .nil⟩, ?_, ?_⟩
  · simp [module]
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, .nil, .nil, .nil, alloc s a, rfl⟩

theorem preserved {s : Store H} {i : Nat} {fi : FuncInst H}
    (a : Nat) (hf : s.funcs[i]? = some fi) : (linked s a).funcs[i]? = some fi := by
  have hi := (List.getElem?_eq_some_iff.mp hf).1
  simp only [linked, List.append_assoc, List.getElem?_append_left hi, hf]

theorem installed {s : Store H} {a : Nat} {fi : FuncInst H} (hf : s.funcs[a]? = some fi) :
    Installed (linked s a) a s.funcs.length := by
  refine ⟨⟨fi, preserved a hf⟩, ?_, ?_⟩ <;>
    simp [linked, List.append_assoc]

end Silmaril.Proofs.Wasm.Execution.ForthLinked
