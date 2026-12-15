module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBinary.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBinary.Model
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBinary.Compile

public section

/-! # Exact Core reconstruction for a recognized binary integer function

Recognition recovers the original writes and result in the function's entry
context. Every call is to function zero and takes two operands of the same
width. The local count bound permits exact lowering of absolute indices.
There is no bound on expression depth or write count.

The conclusion concerns Core module equality and certified validation.
It makes no assertion about Wasm byte encodings or execution.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

variable {name : String} {t : Wasm.IntType} {nl : Nat} {code : List Wasm.Instr}
  {xs : List Fold.Term} {ws : List (Instr Loc)}

open Wasm.Validation in
/-- The entry slots and signature allow construction as well as inversion of
a recognition witness. No prior module validation is required. -/
theorem binary_read_iff (name : String) (t : Wasm.IntType) (nl : Nat) (code : List Wasm.Instr) :
    ∃ C d ps rs, IntegerInputs C ∧
      C.locals = List.replicate (2 + nl) ⟨.set, Ty.num (.int t)⟩ ∧
      C.funcs = [d] ∧ funcOfDef? d = some (ps, rs) ∧
      ps.toList = [Ty.num (.int t), Ty.num (.int t)] ∧ rs.toList = [Ty.num (.int t)] ∧
      ∀ xs ws, readFunc (binaryModule name t nl code) 0 = some (xs, ws) ↔
        Body C (.int t) xs ws ∧ Fold.flattenList xs = code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericBinary.binary_read_iff name t nl code

open FnBodyRoundTrip in
/-- Render and parse the full run including declared locals via
`render_body` and `stmtList_cursor`. -/
theorem binary_source (h : readFunc (binaryModule name t nl code) 0 = some (xs, ws)) :
    ∃ s ss, fbWax s ss = (List.range nl).map (fun j => (DStmt.decl (2 + j)).wax t) ++ ws ∧
      ∀ x ∈ s :: ss, StmtRT x := by
  obtain ⟨_, _, _, _, hi, _, _, _, _, _, hr⟩ := binary_read_iff name t nl code
  exact declared_source hi ((hr xs ws).mp h).1 2 nl (fun _ => t)

/-- Both parsers return the same located AST. The validated output projects
to the entire input module, including both type entries and the export. -/
theorem binary_roundTrip (bound : 2 + nl < 2 ^ 32)
    (h : readFunc (binaryModule name t nl code) 0 = some (xs, ws)) :
    let m := binaryModule name t nl code
    let ast := binaryAst name t nl ws
    Wasm.Validation.ModuleValid m ∧ Convert.decompile m = .ok ast ∧
      ∃ text p out, Render.render ast = .ok text ∧ parseString text = .ok p ∧
        parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = ast ∧
        Pipeline.toOutput {} p = .ok out ∧
        Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] }) ∧
        (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericBinary.binary_roundTrip bound h

/-- The composed production round trip returns the original Core module. -/
theorem binary_pipeline (bound : 2 + nl < 2 ^ 32)
    (h : readFunc (binaryModule name t nl code) 0 = some (xs, ws)) :
    RoundTrip.pipeline (binaryModule name t nl code) = .ok (binaryModule name t nl code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericBinary.binary_pipeline bound h

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
