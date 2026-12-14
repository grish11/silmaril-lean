module

public import Silmaril.Proofs.Wasm.Execution.ForthLinked.Invoke
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Source
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Link
public import Silmaril.Wasm.Execution.Core.Entry.Thms

/-! Concrete dictionaries and exact finite observations in the host-free profile. -/

public section
namespace Silmaril.Wasm.Execution.ForthLinked.Proofs

open Core Numerics Validation
open SingleThreaded (profile GrowOracle)
open SingleThreaded.Det (noHost)
open ForthVM (Cell)

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {s t : Store H} {a b : Nat} {code input : Cell} {e : Example}

private theorem keeps : KeepsFunctions (noHost (H := H)) := fun _ _ _ _ _ h => h.elim

private theorem lift_run {source dest : Config H} (h : Steps P noHost source dest) :
    Steps P host source dest :=
  Relation.ReflTransGen.mono (fun _ _ step => Step.of_noHost host step) _ _ h

/-- Every terminal execution agrees with the witnessed run, including its entire store. -/
theorem finishes_iff {o : GrowOracle} {r q : Result} {dest : Config H}
    (hi : Installed s a b) (h : Runs (profile o) noHost a s code (.one input) t r) :
    Entry.Finishes (profile o) noHost (invoke s b [.i32 code, .i32 input]) dest q ↔
      dest = ⟨t, {}, r.toAdmin⟩ ∧ q = r := by
  have run : Entry.Finishes (profile o) noHost (invoke s b [.i32 code, .i32 input])
      ⟨t, {}, r.toAdmin⟩ r := ⟨invoke_steps keeps hi h, rfl⟩
  exact ⟨fun other => Entry.finishes_unique other run, fun ⟨hd, hq⟩ => hd ▸ hq ▸ run⟩

theorem closed_steps (hi : Installed s a b) (ok : ForthVM.spec code input ≠ -1) :
    Steps P host (invoke s b [.i32 code, .i32 input]) ⟨s, {}, vals [.i64 (ForthVM.spec code input)]⟩ :=
  lift_run (invoke_steps keeps hi (closed_runs code input ok))

theorem example_word_steps {mi : ModuleInst}
    (h : s.funcs[a]? = some ⟨wordType, mi, .wasm e.func⟩) (x : Cell) :
    Steps P host (invoke s a [.i32 x]) ⟨s, {}, vals [.i32 (e.apply x)]⟩ := by
  let f := Frame.forCall mi [.i32 x] []
  have he : Expand wordType (Ty.funcOf [.i32] [.i32]) := Expand.iff.mpr rfl
  apply invoke_body (g := f) (r := .values [.i32 (e.apply x)]) h he rfl (by simp)
  cases e with
  | inc =>
    exact (get (f := f) (i := ⟨0⟩) (x := x) rfl [] _).tail
      (.numeric (.intBinOp (t := .i32) (op := .add) rfl))
  | double =>
    exact (get (f := f) (i := ⟨0⟩) (x := x) rfl [] _).tail
      (.numeric (.intBinOp (t := .i32) (op := .mul) rfl))

theorem example_runs (P : Profile) (host : HostSemantics H) (e : Example) (code input : Cell) :
    let s := linked (e.store H) 0
    Runs P host 0 s code (.one input) s (.values [.i64 (pureSpec e.apply code input)]) :=
  pure_runs (example_word_steps (mi := exampleInst) rfl) code input

theorem example_invoke_steps (P : Profile) (host : HostSemantics H) (e : Example) (code input : Cell) :
    let s := linked (e.store H) 0
    Steps P host (invoke s 1 [.i32 code, .i32 input])
      ⟨s, {}, vals [.i64 (pureSpec e.apply code input)]⟩ := by
  have hi : Installed (linked (e.store H) 0) 0 1 := installed (fi := ⟨wordType, exampleInst, .wasm e.func⟩) rfl
  exact lift_run (invoke_steps keeps hi (example_runs P noHost e code input))

end Silmaril.Wasm.Execution.ForthLinked.Proofs
