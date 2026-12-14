module

public import Silmaril.Wasm.Execution.ForthLinked.Instance
public import Silmaril.Wasm.Execution.Core.Entry.Defs
import Silmaril.Wasm.Validation.Check.Validate
import Silmaril.Wasm.Verify.Kernel.Defs

/-! Allocation and validation in the shared Core store. -/

public section
namespace Silmaril.Wasm.Execution.ForthLinked.Proofs

open Core Numerics Validation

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

theorem resolveWord?_iff {s : Store H} {dict : ModuleInst} {a : Nat} :
    resolveWord? s dict = some a ↔ Game.Accept.exportFunc? dict "word" = some a ∧
      ∃ mi fn, s.funcs[a]? = some ⟨wordType, mi, .wasm fn⟩ := by
  unfold resolveWord? Game.Accept.exportFunc?
  simp only [Option.bind_eq_bind]
  cases dict.exports.find? (·.name = "word") with
  | none => simp
  | some export_ =>
    cases export_ with
    | mk name addr =>
      cases addr <;> simp only [Option.bind_some] <;> simp
      case func b =>
        cases h : s.funcs[b]? with
        | none => by_cases hab : b = a <;> simp_all
        | some fi =>
          rcases fi with ⟨ty, mi, code⟩
          cases code <;> by_cases hab : b = a <;> simp_all

theorem link_word {dict : Entry.Ready H} {a : Nat}
    (h : resolveWord? dict.store dict.instance_ = some a) :
    let s := linked dict.store a
    let b := dict.store.funcs.length
    Entry.ReadyAfter P host ⟨dict.store, module, [.func a]⟩ ⟨s, modInst a b⟩ ∧
    resolveWord? s dict.instance_ = some a ∧ Installed s a b := by
  obtain ⟨name, mi, fn, hf⟩ := resolveWord?_iff.mp h
  exact ⟨⟨_, _, instantiate P host (.func hf), ⟨.refl, rfl⟩, rfl⟩,
    resolveWord?_iff.mpr ⟨name, mi, fn, preserved a hf⟩, installed hf⟩

theorem word_invoke_ok {s : Store H} {dict : ModuleInst} {a : Nat}
    (h : resolveWord? s dict = some a) (x : BitVec 32) : InvokeOk s a [.i32 x] := by
  obtain ⟨_, mi, fn, hf⟩ := resolveWord?_iff.mp h
  have he : Expand wordType (Ty.funcOf [.i32] [.i32]) := Expand.iff.mpr rfl
  exact ⟨_, _, _, hf, he, .cons (.num _) .nil⟩

end Silmaril.Wasm.Execution.ForthLinked.Proofs
