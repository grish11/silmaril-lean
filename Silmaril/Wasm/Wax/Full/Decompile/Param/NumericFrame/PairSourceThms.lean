module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.PairSource

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Pair

open Wasm.Validation

theorem readFunc_iff (P : Pair) (a b t xs ws) :
    readFunc (P.core a b) (tyNum t) = some (xs, ws) ↔
      Body (P.entry t) (.int t) xs ws ∧ Fold.flattenList xs = (if t = .i32 then a else b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two.readFunc_iff P a b t xs ws

variable {P : Pair} {xs ys : List Fold.Term} {us vs : List (Instr Loc)}

theorem valid (hn : P.name .i32 ≠ P.name .i64)
    (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs) :
    ModuleValid (P.core (Fold.flattenList xs) (Fold.flattenList ys)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two.valid hn h g

theorem decompile (hn : P.name .i32 ≠ P.name .i64)
    (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs) :
    Convert.decompile (P.core (Fold.flattenList xs) (Fold.flattenList ys)) = .ok (P.ast us vs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two.decompile hn h g

theorem parse (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs) :
    ∃ text p, Render.render (P.ast us vs) = .ok text ∧ parseString text = .ok p ∧
      parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = P.ast us vs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two.parse h g

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Pair
