module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.PairSourceThms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.PairCompile

public section

/-! # Exact Core reconstruction for two integer functions

Function 0 uses type 0 and returns i32. Function 1 uses type 1 and returns i64.
Each has its own finite parameter and local vectors. Both are exported in
index order with distinct names. The body grammar uses the caller's slots
and both callee signatures. It supports forward, backward and recursive calls.

The source-only results are in `PairSourceThms`. These compile-back results
concern Core equality, without a binary writer or execution claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Pair

variable {P : Pair} {xs ys : List Fold.Term} {us vs : List (Instr Loc)}

theorem compile (hn : P.name .i32 ≠ P.name .i64)
    (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs)
    {p : Module Loc} (hl : relocModule Loc.dummy p = P.ast us vs) :
    let m := P.core (Fold.flattenList xs) (Fold.flattenList ys)
    Pipeline.openConds p = [] ∧ ∃ lowered out, Lower.lowerModule p = .ok lowered ∧
      Resolve.module_ {} lowered = .ok out ∧ Pipeline.toOutput {} p = .ok out ∧
      Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] }) ∧
      (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two.compile hn h g hl

theorem roundTrip (hn : P.name .i32 ≠ P.name .i64)
    (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs) :
    let m := P.core (Fold.flattenList xs) (Fold.flattenList ys)
    let ast := P.ast us vs
    Wasm.Validation.ModuleValid m ∧ Convert.decompile m = .ok ast ∧
      ∃ text p lowered out, Render.render ast = .ok text ∧ parseString text = .ok p ∧
        parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = ast ∧ Pipeline.openConds p = [] ∧
        Lower.lowerModule p = .ok lowered ∧ Resolve.module_ {} lowered = .ok out ∧
        Pipeline.toOutput {} p = .ok out ∧
        Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] }) ∧
        (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two.roundTrip hn h g

theorem pipeline (hn : P.name .i32 ≠ P.name .i64)
    (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs) :
    let m := P.core (Fold.flattenList xs) (Fold.flattenList ys)
    RoundTrip.pipeline m = .ok m :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two.pipeline hn h g

/-- Recognition at each position supplies the two grammar derivations. -/
theorem read_pipeline (hn : P.name .i32 ≠ P.name .i64) {a b}
    (h : readFunc (P.core a b) 0 = some (xs, us)) (g : readFunc (P.core a b) 1 = some (ys, vs)) :
    RoundTrip.pipeline (P.core a b) = .ok (P.core a b) := by
  obtain ⟨u, e⟩ := (P.readFunc_iff a b .i32 xs us).mp h
  obtain ⟨v, f⟩ := (P.readFunc_iff a b .i64 ys vs).mp g
  simpa [e, f] using pipeline hn u v

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Pair
