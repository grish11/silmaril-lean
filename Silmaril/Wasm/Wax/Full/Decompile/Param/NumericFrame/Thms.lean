module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.SourceThms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Compile

public section

/-! # Exact certified Core reconstruction of one integer function

Type slots zero and one return i32 and i64 respectively. Each has its own
finite integer parameter list. Either slot can be selected. The selected
parameters precede the declared locals in absolute index order.

The grammar admits integer constants, local reads, binary operations, direct
self-calls, and ordered writes followed by one result. Every referenced index
is a Core index and must have a slot. No additional bound on the number of
slots, arguments, writes, or nesting depth is assumed. The generated names,
literal spellings and escaped export come from the ordinary decompiler.

Import `NumericFrame.SourceThms` for recognition, validation, decompilation
and parsing independently of the compile-back proof. These results concern
Core module equality. They make no assertion about encoding or execution.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame

variable {F : Frame} {xs : List Fold.Term} {ws : List (Instr Loc)}

/-- Compile any located AST that erases to the generated module. -/
theorem compile (name : String) (h : Body F.entry (.int F.result) xs ws) {p : Module Loc}
    (hl : relocModule Loc.dummy p = F.ast name ws) :
    let m := F.core name (Fold.flattenList xs)
    ∃ lowered out, Lower.lowerModule p = .ok lowered ∧ Resolve.module_ {} lowered = .ok out ∧
      Pipeline.toOutput {} p = .ok out ∧
      Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] }) ∧
      (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.compile name h hl

/-- Both parser entries produce the same located AST and the resolved payload certifies the original Core module. -/
theorem roundTrip (name : String) (h : Body F.entry (.int F.result) xs ws) :
    let m := F.core name (Fold.flattenList xs)
    let ast := F.ast name ws
    Wasm.Validation.ModuleValid m ∧ Convert.decompile m = .ok ast ∧
      ∃ text p lowered out, Render.render ast = .ok text ∧ parseString text = .ok p ∧
        parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = ast ∧
        Lower.lowerModule p = .ok lowered ∧ Resolve.module_ {} lowered = .ok out ∧
        Pipeline.toOutput {} p = .ok out ∧
        Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] }) ∧
        (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.roundTrip name h

/-- The composed production round trip, on the independent body grammar. -/
theorem pipeline (name : String) (h : Body F.entry (.int F.result) xs ws) :
    let m := F.core name (Fold.flattenList xs)
    RoundTrip.pipeline m = .ok m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.pipeline name h

/-- Recognition via the production typed fold recovers the grammar and the exact code. -/
theorem read_pipeline {name code} (h : readFunc (F.core name code) 0 = some (xs, ws)) :
    RoundTrip.pipeline (F.core name code) = .ok (F.core name code) := by
  obtain ⟨body, rfl⟩ := (F.readFunc_iff name code xs ws).mp h
  exact pipeline name body

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame
