module

import Silmaril.Wasm.Wax.Full.Conditions.Defs
import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
meta import Silmaril.Wasm.Wax.Full.Conditions.Defs
meta import Silmaril.Wasm.Wax.Full.FrontEnd.Defs

/-! # `apply` then specialization against `-D`: inside and outside the bridge's domain

For each source and full `-D` assignment, `bridge` compares the module `-D` gives
(`specialize env`) with the one `Pipeline` checks for the kept configuration that agrees
with the assignment (`specialize [("<configuration>", .bool true)] (apply vs ρ m)`), and
reports whether the module is in the domain of `Conditions.Thms.specialize_apply`
(`occUnwalkedModule m = []`).

Inside the domain the two are equal, as the theorem says. Outside it they differ: `-D`
does not walk data and element segments, table initializers or attribute values, so it
leaves a condition there untouched while `apply` makes it constant. Each of those modules
is rejected by `wax` v0.3.0 and by the full compiler with every `-D` (attributes on a
segment are not allowed; offsets and initializers must be constant; an annotation's value
must be a literal). -/

namespace Silmaril.Wasm.Wax.Full.Conditions.Bridge.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-- `(in domain, equal)` for a source under a full assignment, or `none` if a step fails. -/
def bridge (src : String) (env : List (String × CondValue)) : Option (Bool × Bool) := do
  let m ← (parseString src).toOption
  let conds := collect m
  let vs ← (conds.foldlM scan []).toOption
  let cs ← (configurations vs conds).toOption
  let target := conds.map fun c => (evalCond env c).toOption.map (· == .true_)
  let ρ ← cs.find? fun ρ => conds.map (some ∘ eval vs ρ) == target
  let d ← (specialize env m).toOption
  let a ← (specialize [("<configuration>", .bool true)] (apply vs ρ m)).toOption
  return (occUnwalkedModule m |>.isEmpty, d == a)

def a1 : List (String × CondValue) := [("a", .bool true)]

-- Inside the domain: equal.
#guard bridge "#[export = \"f\", if(a)]\nfn f() {}\n" a1 == some (true, true)
#guard bridge "#[export = \"g\", if(a)]\nconst g: i32 = 1;\n" a1 == some (true, true)
#guard bridge "import \"env\" { #[export = \"q\", if(a)] fn q(); }\n" a1 == some (true, true)
#guard bridge "const g: i32 = do { #[if(a)] { nop; } 1; };\n" a1 == some (true, true)
#guard bridge "fn h(x: i32) {}\nfn f() { h(do { #[if(a)] { nop; } 1; }); }\n" a1 == some (true, true)
#guard bridge ("#[if(a)] { #[if(b)] { fn h() { #[if(a)] { nop; } } } }\n" ++
    "#[export = \"k\", if(b)]\nfn k() {}\n") [("a", .bool true), ("b", .bool false)] ==
  some (true, true)
#guard bridge "#[if(v >= (1, 2, 0))] { fn h() {} } #[else] { fn h2() {} }\n"
    [("v", .version 1 3 0)] == some (true, true)
#guard bridge "#[if(t = \"wasi\")] { fn h() {} }\n" [("t", .string "web".toUTF8.toList)] ==
  some (true, true)
-- An unused binding of another kind is no diagnostic.
#guard bridge "#[if(a)] { fn h() {} }\n" [("a", .bool true), ("b", .version 1 0 0)] ==
  some (true, true)

-- Outside the domain: `-D` leaves the condition, `apply` makes it constant.
#guard bridge "memory m: i32 [1];\n#[export = \"x\", if(a)]\ndata d @ m[0] = \"ab\";\n" a1 ==
  some (false, false)
#guard bridge "fn f() {}\ntable t: &?func [4];\n#[export = \"x\", if(a)]\nelem e: &?func @ t[0] = [f];\n"
    a1 == some (false, false)
#guard bridge "memory m: i32 [1];\ndata d @ m[do { #[if(a)] { nop; } 0; }] = \"ab\";\n" a1 ==
  some (false, false)
#guard bridge "fn f() {}\ntable t: &?func [4] = do { #[if(a)] { nop; } null; };\n" a1 ==
  some (false, false)
#guard bridge "fn f() {}\ntable t: &?func [4];\nelem e: &?func @ t[do { #[if(a)] { nop; } 0; }] = [f];\n"
    a1 == some (false, false)
#guard bridge "#[priority = do { #[if(a)] { nop; } 1; }]\nfn f() {}\n" a1 == some (false, false)

end Silmaril.Wasm.Wax.Full.Conditions.Bridge.Tests
