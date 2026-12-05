module

import Silmaril.Wasm.Wax.Full.Conditions.Defs
import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
meta import Silmaril.Wasm.Wax.Full.Conditions.Defs
meta import Silmaril.Wasm.Wax.Full.FrontEnd.Defs

/-! # Partial `-D`: specialization in two steps against one

For a source and bindings `e₁`, `e₂`, `law` compares, on the shipped `specialize`:
* `seq`: `specialize e₂` applied to `specialize e₁ m`;
* `comp`: `specialize (e₁ ++ e₂) m`, one `-D` with both;
* `idem`: `specialize e₁` applied twice, against once;
and reports `(seq = comp, idem holds, conditions left open by e₁)`. Module equality is the
derived `BEq` (locations included).

Positive fixtures have disjoint bindings of the right kinds (the hypotheses of
`Conditions.Thms.evalCond_compose`, whose module-level counterpart is checked here, not
proved). The two negative fixtures are witnesses against dropping a hypothesis: an
overlap (the combined `-D` takes the later binding; the first pass has already decided),
and a binding of the wrong kind under a short-circuit (the first pass reports a
diagnostic the combined pass never evaluates). -/

namespace Silmaril.Wasm.Wax.Full.Conditions.Defines.Tests

open Silmaril.Wasm.Wax.Full

def same (a b : Except String (Module Loc)) : Bool := match a, b with
  | .ok x, .ok y => x == y
  | .error x, .error y => x == y
  | _, _ => false

def law (src : String) (e₁ e₂ : List (String × CondValue)) : Option (Bool × Bool × Nat) := do
  let m ← (parseString src).toOption
  let s1 := specialize e₁ m
  let left := match s1 with | .ok m1 => (Conditions.collect m1).length | .error _ => 0
  return (same (s1 >>= specialize e₂) (specialize (e₁ ++ e₂) m), same (s1 >>= specialize e₁) s1, left)

def B (b : Bool) : CondValue := .bool b

def src1 : String :=
  "#[if(all(a, b, c))] { fn f() {} }\n" ++
  "fn g() { #[if(any(a, all(b, c)))] { nop; } #[else] { unreachable; } }\n" ++
  "#[export = \"x\", if(not(all(a, b)))]\nfn h() {}\n"

def src2 : String :=
  "#[if(v >= (1, 0, 0))] { fn f() {} } #[else] { #[if(t = \"w\")] { fn f() {} } }\n"

def src3 : String :=
  "#[if(a)] { #[if(b)] { fn f() {} } #[else] { fn g() {} } }\nfn k() { #[if(not(a))] { #[if(b)] { nop; } } }\n"

-- Positive: disjoint, well-kinded bindings; residual guards shrink step by step.
#guard law src1 [("a", B true)] [("b", B true)] == some (true, true, 2)
#guard law src1 [("c", B true)] [("a", B false)] == some (true, true, 3)
#guard law src1 [("zz", B true)] [("b", B false)] == some (true, true, 3)
#guard law src2 [("t", .string "w".toUTF8.toList)] [("v", .version 0 9 0)] == some (true, true, 1)
#guard law src3 [("b", B false)] [("a", B true)] == some (true, true, 2)
#guard law src3 [("a", B false)] [("b", B true)] == some (true, true, 1)
-- An empty first or second `-D` (`specialize []` is the identity).
#guard law src2 [] [("v", .version 2 0 0)] == some (true, true, 2)
#guard law src2 [("v", .version 2 0 0)] [] == some (true, true, 0)

-- Negative: an overlap (`a` bound in both) breaks the two-step law.
#guard law src1 [("a", B true)] [("a", B false)] == some (false, true, 2)
-- Negative: a binding of the wrong kind under a short-circuit. The first pass binds only
-- `t`, to a boolean, and reports a diagnostic; the combined pass short-circuits on `a`.
#guard law "#[if(any(a, t = \"x\"))] { fn f() {} }\n" [("t", B true)] [("a", B true)] ==
  some (false, true, 0)

end Silmaril.Wasm.Wax.Full.Conditions.Defines.Tests
