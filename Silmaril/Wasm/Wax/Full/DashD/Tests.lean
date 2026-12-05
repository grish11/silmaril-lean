module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Full `-D` compilation against the configuration check: regression fixtures

For each source and full `-D` assignment, `agree` checks, on the shipped functions:
1. `compileWat` under `-D` equals `toWat` on the specialized module of the kept
   configuration agreeing with the assignment (`DashD.Thms.compileWat_full`), and that
   module has no open condition;
2. the lowering `checkConfigurations` stores for that configuration (in a run without
   `-D`), rendered, is the `-D` output. This second part is not proved (the check's cache
   compares modules with an opaque `BEq`); it is checked on these fixtures only. -/

namespace Silmaril.Wasm.Wax.Full.DashD.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Pipeline Silmaril.Wasm.Wax.Full.Target

def agree (src : String) (env : List (String × CondValue)) : Bool := Id.run do
  let some m := (parseString src).toOption | return false
  let conds := openConds m
  let some vs := (conds.foldlM Conditions.scan []).toOption | return false
  let some cs := (Conditions.configurations vs conds).toOption | return false
  let target := conds.map fun c => (evalCond env c).toOption.map (· == CondResult.true_)
  let some ρ := cs.find? (fun ρ => conds.map (some ∘ Conditions.eval vs ρ) == target) | return false
  let some mc := (specialize [("<configuration>", .bool true)] (Conditions.apply vs ρ m)).toOption
    | return false
  let o : Options := { defines := env }
  let dashD := compileWat o .wax src.toUTF8
  let viaRep := toWat o .wax mc
  let some (_, lowered) := (checkConfigurations {} m).toOption | return false
  let some t := lowered.lookup ρ | return false
  let stored := (Wat.renderModule .wax t).mapError Error.encode
  let sameStr (a b : Except Error String) : Bool := match a, b with
    | .ok x, .ok y => x == y | _, _ => false
  return (openConds mc).isEmpty && sameStr dashD viaRep && sameStr dashD stored

#guard agree "#[if(a)] { fn f() -> i32 { 1; } } #[else] { fn f() -> i32 { 2; } }\n#[export = \"f\", if(a)]\nfn g() {}\n"
  [("a", .bool true)]
#guard agree "#[if(a)] { fn f() -> i32 { 1; } } #[else] { fn f() -> i32 { 2; } }\n#[export = \"f\", if(a)]\nfn g() {}\n"
  [("a", .bool false)]
#guard agree ("#[if(a)] { fn x() {} } #[else] { #[if(b)] { fn y() {} } #[else] { fn z() {} } }\n" ++
    "fn f() { #[if(a)] { nop; } #[else] { #[if(b)] { unreachable; } #[else] { nop; nop; } } }\n")
  [("a", .bool false), ("b", .bool false)]
#guard agree "#[if(v >= (1, 2, 0))] { fn h() -> i32 { 1; } } #[else] { fn h() -> i32 { 0; } }\n"
  [("v", .version 1 3 0)]
#guard agree "#[if(t = \"wasi\")] { fn h() {} }\nfn k() { #[if(t != \"web\")] { nop; } }\n"
  [("t", .string "web".toUTF8.toList)]

end Silmaril.Wasm.Wax.Full.DashD.Tests
