module

import Silmaril.Wasm.Execution.ForthLinked.Thms
import Silmaril.Data.IncludeBytes

/-! File identity, linking failures and concrete Core executions. -/

namespace Silmaril.Wasm.Execution.ForthLinked

open Core Numerics

-- Re-elaborate this file after rebuilding the binaries. Lake does not track include_bytes.
example : bytes = include_bytes "../../../../examples/wasm-demos/forth-linked/forth.wasm" := by decide +kernel
example : Example.inc.bytes = include_bytes "../../../../examples/wasm-demos/forth-linked/inc.wasm" := by decide +kernel
example : Example.double.bytes = include_bytes "../../../../examples/wasm-demos/forth-linked/double.wasm" := by decide +kernel

-- A missing name, a dangling address, a wrong signature and a host stub.
example : resolveWord? (Example.inc.store Nat) {} = none := rfl
example : resolveWord? ({} : Store Nat) exampleInst = none := rfl
example : resolveWord? (linked (Example.inc.store Nat) 0)
    { exports := [⟨"word", .func 1⟩] } = none := by decide +kernel
example : resolveWord? ({ funcs := [⟨wordType, {}, .host 42⟩] } : Store Nat)
    exampleInst = none := rfl

example : pureSpec Example.inc.apply 0x70000000 (-1) = 0 := by decide +kernel
example : pureSpec Example.inc.apply 0x579 7 = 5 := by decide +kernel
example : pureSpec Example.inc.apply 0x711 7 = -3 := by decide +kernel
example : pureSpec Example.inc.apply 0x71 7 = -4 := by decide +kernel

variable {H : Type} (P : Profile) (host : HostSemantics H)

example : let s := linked (Example.inc.store H) 0
    Steps P host (invoke s 1 [.i32 0x77, .i32 7]) ⟨s, {}, vals [.i64 9]⟩ :=
  example_invoke_steps P host .inc 0x77 7

example : let s := linked (Example.double.store H) 0
    Steps P host (invoke s 1 [.i32 0x77, .i32 7]) ⟨s, {}, vals [.i64 28]⟩ :=
  example_invoke_steps P host .double 0x77 7

example : let s := linked (Example.double.store H) 0
    Steps P host (invoke s 1 [.i32 0x72, .i32 7]) ⟨s, {}, vals [.i64 (-2)]⟩ :=
  example_invoke_steps P host .double 0x72 7

end Silmaril.Wasm.Execution.ForthLinked
