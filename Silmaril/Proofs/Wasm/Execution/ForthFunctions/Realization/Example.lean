module

public import Silmaril.Wasm.Execution.ForthFunctions.Realization.Defs
import Silmaril.Wasm.Execution.ForthFunctions.Thms
import Silmaril.Wasm.Verify.Kernel.Defs

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions.Realization

open Silmaril.Wasm Silmaril.Wasm.Execution Silmaril.Wasm.Execution.ForthFunctions
open Silmaril.Wasm.Execution.ForthFunctions.Realization Core SingleThreaded Validation Silmaril.Calculi

variable (b : Bool)

theorem store_ok : StoreOk (ready b).store := by
  have hs : StoreOk (input b).store := by constructor <;> simp [input]
  exact (start?_sound hs (Option.some_get (loaded b)).symm).2.2

private theorem pair_resolves :
    Resolves (ready b).instance_ (ready b).store "pair" ⟨1, [Ty.i32, Ty.i64], [Ty.i64, Ty.i32]⟩ := by
  apply resolve?_iff.mp
  cases b <;> kernel_rfl

theorem word_resolves :
    Resolves (ready b).instance_ (ready b).store "calculate" ⟨5, [], [Ty.i64, Ty.i32]⟩ := by
  apply resolve?_iff.mp
  cases b <;> kernel_rfl

theorem both_typed (ts : List Typed.Cell) :
    Nonempty (Forth.Typed.Finite (Typed.system (ready b) (ready b).store)
      Examples.rules.dict word ts (outputs ++ ts)) ∧
    Nonempty (Forth.Typed.Finite (Typed.system (ready b) (ready b).store)
      Examples.rules.dict exported ts (outputs ++ ts)) := by
  constructor
  · refine ⟨.call (ws := [.lit (.i32 10), .lit (.i64 20), .prim "pair"]) rfl
      (.cons (.lit _) (.cons (.lit _) (.prim ?_)))⟩
    exact ⟨_, ⟨_, pair_resolves b, rfl⟩, ts, rfl, rfl⟩
  · exact ⟨.prim ⟨_, ⟨_, word_resolves b, rfl⟩, ts, rfl, rfl⟩⟩

theorem run_word (tail : List Val) :
    run? Examples.rules neverFail (ready b) 6 100 word tail = some (.inl (expected b tail)) := by
  cases b <;> kernel_rfl

theorem run_exported (tail : List Val) :
    run? Examples.rules neverFail (ready b) 2 100 exported tail = some (.inl (expected b tail)) := by
  cases b <;> kernel_rfl

theorem exactly {ws : Examples.Program} (hw : ws = word ∨ ws = exported) (tail : List Val) (reply : Answer Empty) :
    Forth.Effects.Exec Examples.rules (spec neverFail (ready b).instance_)
      (.start ws tail ⟨(ready b).store, none⟩) reply ↔ reply = expected b tail := by
  have run : Forth.Effects.Exec Examples.rules (spec neverFail (ready b).instance_)
      (.start ws tail ⟨(ready b).store, none⟩) (expected b tail) := by
    apply (exec_iff (store_ok b)).mpr
    rcases hw with rfl | rfl
    · exact ⟨6, 100, run_word b tail⟩
    · exact ⟨2, 100, run_exported b tail⟩
  exact ⟨fun h => exec_unique (store_ok b) h run, fun h => h ▸ run⟩

theorem export_finishes :
    ∃ final, Entry.Finishes (profile neverFail) Det.noHost (invoke (ready b).store 5 []) final
      (.values [.i64 20, .i32 (if b then 7 else 13)]) ∧ final.store = (ready b).store := by
  have hr : handler neverFail (ready b).instance_ 100 "calculate" ⟨[], ⟨(ready b).store, none⟩⟩ =
      some (expected b []) := by cases b <;> kernel_rfl
  have ha : Admits (ready b).instance_ "calculate" ⟨[], ⟨(ready b).store, none⟩⟩
      ⟨⟨5, [], [Ty.i64, Ty.i32]⟩, [], []⟩ := ⟨word_resolves b, rfl, .nil⟩
  obtain ⟨final, r, steps, eq⟩ := (calls_iff (store_ok b) ha).mp (handler_sound (store_ok b) hr)
  cases r with
  | trap | throw _ => cases eq
  | values vs =>
    have out := Forth.Effects.Reply.ok.inj eq.symm
    have vals := congrArg (fun st : State Empty => st.stack.reverse) out
    have same : vs = [.i64 20, .i32 (if b then 7 else 13)] := by simpa using vals
    exact ⟨final, same ▸ steps, congrArg (fun st : State Empty => st.world.store) out⟩

end Silmaril.Proofs.Wasm.Execution.ForthFunctions.Realization
