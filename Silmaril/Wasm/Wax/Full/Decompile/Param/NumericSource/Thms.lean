module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprText.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericSource.Source

public section

/-! # Ordinary source for recognized integer bodies

The witnesses give the renderer's text, lexer segments and statement cursors.
Use `FnBodyRoundTrip.render_body` and `stmtList_cursor` on the same run.
Calls may be empty or nested and their argument widths may differ.
`source` covers the writes and result. `declared_source` adds local declarations.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

open Wasm.Validation CExprParse FnBodyRoundTrip

variable {C : Context} {t : Wasm.IntType}

/-- The expression's ordinary spelling and token kinds are those of a
`CExpr`, including the receiver syntax for rotations. -/
theorem expression (inputs : IntegerInputs C) {a} (h : Value C a)
    (ht : a.type = .int t) : ∃ e : CExpr, e.wax = a.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericSource.expression inputs h ht

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
  Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL in
/-- Parse at any cursor with the budget determined by the token array. -/
theorem expr_cursor {ts : Array LToken} (e : CExpr) {p i : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = e.kinds p ++ u :: r) (hu : Stops p u) :
    ∃ x k, frun (expr ts (64 * (ts.size + 1)) p false) i =
        .ok ((x, k), i + (e.kinds p).length) ∧
      relocInstr Loc.dummy x = e.wax ∧ (k = .plain ∨ k = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericSource.expr_cursor e h hu

/-- All writes and the final value form one nonempty run of ordinary statements. -/
theorem source (inputs : IntegerInputs C) {xs ws} (h : Body C (.int t) xs ws) :
    ∃ s ss, fbWax s ss = ws ∧ ∀ x ∈ s :: ss, StmtRT x :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericSource.source inputs h

theorem read_source (inputs : IntegerInputs C) {code xs ws}
    (h : read C (.int t) code = some (xs, ws)) :
    ∃ s ss, fbWax s ss = ws ∧ ∀ x ∈ s :: ss, StmtRT x :=
  source inputs (read_iff.mp h).1

/-- Prepend local declarations numbered from the parameter count.
The resulting cursor covers the entire statement list. -/
theorem declared_source (inputs : IntegerInputs C) {xs ws} (h : Body C (.int t) xs ws)
    (np nl : Nat) (width : Nat → Wasm.IntType) :
    ∃ s ss, fbWax s ss = (List.range nl).map (fun j => (DStmt.decl (np + j)).wax (width j)) ++ ws ∧
      ∀ x ∈ s :: ss, StmtRT x :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericSource.declared_source inputs h np nl width

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
