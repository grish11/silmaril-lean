module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient

open Lifetime

/-- The local selection must be included in the surrounding lifetime. -/
def signature (outer : Lft) : RecursiveCallable 1 :=
  ⟨1, #v[outer], 1, [(.bound 1, .bound 0)]⟩

def identity : Expr :=
  .recursive .anon [.named "ret", .named "input"] (.app (.var "ret") [.var "input"])

def finish : Expr :=
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 2 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- Load a recursive callable out of its box, then call it through the
loaded value with a separate boxed callable argument. -/
def body : Expr :=
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "frame") (newExpr 2) <|
  .letIn (.named "callee") identity <|
  .letIn (.named "calleeBox") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "calleeBox") (.var "callee")) <|
  .letIn (.named "indirect") (.read .na1 (.var "calleeBox")) <|
  .letIn .anon (deleteExpr 1 (.var "calleeBox")) <|
  .letIn (.named "argument") identity <|
  .letIn (.named "argumentBox") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "argumentBox") (.var "argument")) <|
  Typing.letCall (.var "indirect") [.var "argumentBox"] (.named "result") finish

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient
