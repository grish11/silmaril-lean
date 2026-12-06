module

import Silmaril.Wasm.Wax.Full.Conditions.Defs
import Silmaril.Wasm.Wax.Full.FrontEnd.Defs
meta import Silmaril.Wasm.Wax.Full.Conditions.Defs
meta import Silmaril.Wasm.Wax.Full.FrontEnd.Defs

/-! # Partial `-D`: specialization in two steps against one

For a source and bindings `e₁`, `e₂`, on the shipped `specialize`:
* `seq`: `specialize e₂` applied to `specialize e₁ m`;
* `comp`: `specialize (e₁ ++ e₂) m`, one `-D` with both;
* `law`: both succeed with equal modules (derived `BEq` and `repr`, which prints every
  location), and specializing twice under `e₁` gives the module once does.

Positive fixtures have disjoint bindings of the right kinds (the hypotheses of
`Conditions.Thms.evalCond_compose`, whose module-level counterpart is checked here, not
proved). The two negative fixtures are witnesses against dropping a hypothesis, each pinned by
which side does what: an overlap (both succeed, with different modules: the combined
`-D` takes the later binding, the first pass has already decided), and a binding of the
wrong kind under a short-circuit (the staged first pass fails with the kind diagnostic,
the combined pass succeeds). The same two are given directly on `evalCond`. -/

namespace Silmaril.Wasm.Wax.Full.Conditions.Defines.Tests

open Silmaril.Wasm.Wax.Full

/-- Both steps succeed and give the same module, by derived equality and by `repr`
(which prints every location). -/
def okSame (a b : Except String (Module Loc)) : Bool := match a, b with
  | .ok x, .ok y => x == y && reprStr x == reprStr y
  | _, _ => false

/-- Parse, with a parse failure as an error (so no fixture can pass on a parse regression). -/
def parse (src : String) : Except String (Module Loc) :=
  (parseString src).mapError fun e => s!"parse error: {e.message}"

def seq (src : String) (e₁ e₂ : List (String × CondValue)) : Except String (Module Loc) :=
  parse src >>= specialize e₁ >>= specialize e₂

def comp (src : String) (e₁ e₂ : List (String × CondValue)) : Except String (Module Loc) :=
  parse src >>= specialize (e₁ ++ e₂)

/-- The two-step law, with both sides successful, and idempotence of the first step. A
parse failure makes it false. -/
def law (src : String) (e₁ e₂ : List (String × CondValue)) : Bool :=
  match parse src with
  | .error _ => false
  | .ok m =>
    okSame (seq src e₁ e₂) (comp src e₁ e₂) &&
      okSame (specialize e₁ m >>= specialize e₁) (specialize e₁ m)

/-- A condition's shape, in source syntax (variables by name). -/
partial def shape : Cond → String
  | .var v => v.desc
  | .and l => "all(" ++ ", ".intercalate (l.map shape) ++ ")"
  | .or l => "any(" ++ ", ".intercalate (l.map shape) ++ ")"
  | .not c => "not(" ++ shape c ++ ")"
  | .cmp _ a b => shape a ++ " ? " ++ shape b
  | .string _ => "\"…\""
  | .version .. => "(…)"

/-- The open conditions of a successful result, by shape. -/
def openShapes (r : Except String (Module Loc)) : Option (List String) :=
  r.toOption.map fun m => (Conditions.collect m).map shape

def B (b : Bool) : CondValue := .bool b

def src1 : String :=
  "#[if(all(a, b, c))] { fn f() {} }\n" ++
  "fn g() { #[if(any(a, all(b, c)))] { nop; } #[else] { unreachable; } }\n" ++
  "#[export = \"x\", if(not(all(a, b)))]\nfn h() {}\n"

def src2 : String :=
  "#[if(v >= (1, 0, 0))] { fn f() {} } #[else] { #[if(t = \"w\")] { fn f() {} } }\n"

def src3 : String :=
  "#[if(a)] { #[if(b)] { fn f() {} } #[else] { fn g() {} } }\nfn k() { #[if(not(a))] { #[if(b)] { nop; } } }\n"

-- Positive: disjoint, well-kinded bindings; both sides succeed with equal modules.
#guard law src1 [("a", B true)] [("b", B true)]
#guard law src1 [("c", B true)] [("a", B false)]
#guard law src1 [("zz", B true)] [("b", B false)]
#guard law src2 [("t", .string "w".toUTF8.toList)] [("v", .version 0 9 0)]
#guard law src3 [("b", B false)] [("a", B true)]
#guard law src3 [("a", B false)] [("b", B true)]
-- An empty first or second `-D` (`specialize []` is the identity).
#guard law src2 [] [("v", .version 2 0 0)]
#guard law src2 [("v", .version 2 0 0)] []

-- A source that does not parse makes `law` false (no vacuous pass).
#guard !law "#[if(all(a, b" [("a", B true)] [("b", B true)]

-- The residual guard shrinks: `all(a, b, c)` → `all(b, c)` → `c`.
def src4 : String := "#[if(all(a, b, c))] { fn f() {} }\n"
#guard openShapes (parse src4) == some ["all(a, b, c)"]
#guard openShapes (parse src4 >>= specialize [("a", B true)]) == some ["all(b, c)"]
#guard openShapes (seq src4 [("a", B true)] [("b", B true)]) == some ["c"]
#guard openShapes (comp src4 [("a", B true)] [("b", B true)]) == some ["c"]

-- Negative, overlap (`a` bound in both): both sides succeed, with different modules.
#guard match seq src1 [("a", B true)] [("a", B false)], comp src1 [("a", B true)] [("a", B false)] with
  | .ok x, .ok y => !(x == y)
  | _, _ => false
-- Negative, a binding of the wrong kind under a short-circuit: the staged first pass
-- fails with the kind diagnostic, the combined pass succeeds.
def src5 : String := "#[if(any(a, t = \"x\"))] { fn f() {} }\n"
#guard match seq src5 [("t", B true)] [("a", B true)], comp src5 [("t", B true)] [("a", B true)] with
  | .error msg, .ok _ => (msg.splitOn "is not set to a string").length == 2 &&
      (msg.splitOn "parse error").length == 1
  | _, _ => false

/-! ## The proved domain: field-level guards only (`specialize_compose_fields`) -/

def src6 : String :=
  "#[if(a)] { #[if(b)] { fn f() {} } #[else] { fn g() {} } }\n" ++
  "#[else] { #[if(v >= (1, 0, 0))] { fn h() {} } }\nfn k() {}\n"

-- A branch selected in the second step, inside one left open by the first.
#guard law src6 [("b", B false)] [("a", B true)]
-- The else branch selected in the second step, its inner guard decided in the first.
#guard law src6 [("v", .version 2 0 0)] [("a", B false)]
-- Still residual after both steps (exact locations kept).
#guard law src6 [("b", B true)] [("zz", B false)]
#guard openShapes (seq src6 [("b", B true)] [("zz", B false)]) == some ["a", "v ? (…)"]

/-! ## The proved domain with statement guards (`specialize_compose_stmts_ok`) -/

def src7 : String :=
  "fn f() { #[if(a)] { #[if(b)] { nop; } #[else] { unreachable; } nop; } #[else] { #[if(t = \"w\")] { nop; } } }\n" ++
  "const g: i32 = do { #[if(b)] { nop; } 1; };\n"

-- Statements spliced in the second step, inside a body the first left open.
#guard law src7 [("b", B false)] [("a", B true)]
-- The else body selected in the second step, its guard decided in the first.
#guard law src7 [("t", .string "w".toUTF8.toList)] [("a", B false)]
-- Still residual after both steps (locations kept).
#guard law src7 [("b", B true)] [("zz", B false)]
#guard openShapes (seq src7 [("b", B true)] [("zz", B false)]) == some ["a", "t ? \"…\""]

/-! ## The evaluator itself: one witness per dropped hypothesis of `evalCond_compose` -/

def L (s : String) : Located String := ⟨s, ⟨0, 0⟩⟩

-- Overlap: `a` alone. `e₁` decides it true; the combined `-D` takes `e₂`'s false.
#guard (match evalCond [("a", B true)] (.var (L "a")) with | .ok .true_ => true | _ => false)
#guard (match evalCond ([("a", B true)] ++ [("a", B false)]) (.var (L "a")) with | .ok .false_ => true | _ => false)
-- Wrong kind: `any(a, t = "x")` with `t` a boolean. `e₁ = {t}` alone reports a
-- diagnostic; `e₁ ++ e₂` with `a` true short-circuits before evaluating `t`.
def anyAT : Cond := .or [.var (L "a"), .cmp .eq (.var (L "t")) (.string ⟨"x".toUTF8.toList, ⟨0, 0⟩⟩)]
#guard match evalCond [("t", B true)] anyAT with | .error _ => true | .ok _ => false
#guard (match evalCond ([("t", B true)] ++ [("a", B true)]) anyAT with | .ok .true_ => true | _ => false)

end Silmaril.Wasm.Wax.Full.Conditions.Defines.Tests
