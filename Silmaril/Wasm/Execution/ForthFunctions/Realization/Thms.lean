module

public import Silmaril.Wasm.Execution.ForthFunctions.Realization.Defs
import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Realization.Example

/-! # Exact equivalence of a typed Forth word and a Wasm export at startup -/

public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Realization

open Core SingleThreaded Validation Silmaril.Calculi

variable (b : Bool)

theorem store_ok : StoreOk (ready b).store :=
  Proofs.Wasm.Execution.ForthFunctions.Realization.store_ok b

theorem word_resolves :
    Resolves (ready b).instance_ (ready b).store "calculate" ⟨5, [], [Ty.i64, Ty.i32]⟩ :=
  Proofs.Wasm.Execution.ForthFunctions.Realization.word_resolves b

theorem both_typed (ts : List Typed.Cell) :
    Nonempty (Forth.Typed.Finite (Typed.system (ready b) (ready b).store)
      Examples.rules.dict word ts (outputs ++ ts)) ∧
    Nonempty (Forth.Typed.Finite (Typed.system (ready b) (ready b).store)
      Examples.rules.dict exported ts (outputs ++ ts)) :=
  Proofs.Wasm.Execution.ForthFunctions.Realization.both_typed b ts

theorem run_word (tail : List Val) :
    run? Examples.rules neverFail (ready b) 6 100 word tail = some (.inl (expected b tail)) :=
  Proofs.Wasm.Execution.ForthFunctions.Realization.run_word b tail

theorem run_exported (tail : List Val) :
    run? Examples.rules neverFail (ready b) 2 100 exported tail = some (.inl (expected b tail)) :=
  Proofs.Wasm.Execution.ForthFunctions.Realization.run_exported b tail

/-- Both computations have a singleton behavior for every suffix at the post-start store. -/
theorem exactly {ws : Examples.Program} (hw : ws = word ∨ ws = exported) (tail : List Val) (reply : Answer Empty) :
    Forth.Effects.Exec Examples.rules (spec neverFail (ready b).instance_)
      (.start ws tail ⟨(ready b).store, none⟩) reply ↔ reply = expected b tail :=
  Proofs.Wasm.Execution.ForthFunctions.Realization.exactly b hw tail reply

theorem export_finishes :
    ∃ final, Entry.Finishes (profile neverFail) Det.noHost (invoke (ready b).store 5 []) final
      (.values [.i64 20, .i32 (if b then 7 else 13)]) ∧ final.store = (ready b).store :=
  Proofs.Wasm.Execution.ForthFunctions.Realization.export_finishes b

end Silmaril.Wasm.Execution.ForthFunctions.Realization
