module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient

def tagged : Layout := .sum [.unit]

def first : Layout := .sum [.unit, .unit]

def fields : List Layout := [first, .unit, tagged]

def inputVariants : List Layout := [.unit, tagged]

/-- A single bound caller lifetime appears in the product input and field result. -/
def scheme : FunctionScheme 1 :=
  .forLifetimes (m := 1) ⟨#v[.unique (.bound 0) (.product fields)], .unique (.bound 0) tagged⟩

/-- Move the product view out of the input box, project the field at offset
one, and reuse the wrapper for the returned view. -/
def projectField : Expr :=
  .letIn (.named "product") (.read .na1 (.var "input")) <|
  .letIn (.named "field") (productOffsetPath (.var "product") 1) <|
  .letIn .anon (.write .na1 (.var "input") (.var "field")) <|
  .app (.var "calleeReturn") [.var "input"]

def cleanup : Expr :=
  .letIn .anon endLifetimeExpr <|
  .letIn .anon (deleteExpr 2 (.var "owner")) <|
  .letIn .anon (deleteExpr 3 (.var "frame")) <|
  .letIn (.named "unit") (newExpr 0) <|
  .app (.var "return") [.var "unit"]

/-- Read the returned field while its caller lifetime is live. -/
def inspectResult : Expr :=
  .letIn (.named "returned") (.read .na1 (.var "result")) <|
  .letIn .anon (deleteExpr 1 (.var "result")) <|
  .case (.read .na1 (.var "returned")) [cleanup]

def borrowAndCall : Expr :=
  .letIn .anon newLifetimeExpr <|
  .letIn (.named "arg") (newExpr 1) <|
  .letIn .anon (.write .na1 (.var "arg") (.var "owner")) <|
  Typing.letCall (.var "project") [.var "arg"] (.named "result") inspectResult

/-- The unit arm exposes a tag slice, a zero-width payload, and one padding
cell. Give the two occupied cells distinct tags, then borrow the reassembled product. -/
def initFields : Expr :=
  .letIn .anon (sumUnitExpr 1 (productOffsetPath (.var "owner") 0)) <|
  .letIn .anon (sumUnitExpr 0 (productOffsetPath (.var "owner") 1)) <|
  borrowAndCall

def projectedCallBody : Expr :=
  .letIn (.named "project") (.recursive .anon [.named "calleeReturn", .named "input"] projectField) <|
  .letIn (.named "frame") (newExpr 3) <|
  .letIn (.named "owner") (newExpr 2) <|
  .letIn .anon (sumUnitExpr 0 (.var "owner")) <|
  .case (.read .na1 (.var "owner")) [initFields,
    .letIn .anon (deleteExpr 2 (.var "owner")) <|
    .letIn .anon (deleteExpr 3 (.var "frame")) <|
    .letIn (.named "unit") (newExpr 0) <|
    .app (.var "return") [.var "unit"]]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient
