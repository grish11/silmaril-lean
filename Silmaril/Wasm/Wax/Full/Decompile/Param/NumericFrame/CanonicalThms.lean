module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CanonicalDefs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.ByteEntryThms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Canonical
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.NormalForm

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Wire

open Wasm.Binaryen.Exe

variable {F : Frame} {name : String} {xs : List Fold.Term} {ws : List (Instr Loc)}

/-- This expression calculation applies to any integer input context, including
calls to other functions. Constants use signed LEB128 and indices use unsigned LEB128. -/
theorem expression {C t} (inputs : IntegerInputs C) (h : Body C (.int t) xs ws) :
    let code := Fold.flattenList xs
    encExpr code = .ok (expr code) ∧ Wasm.Binary.Core.Expr.dataIdxs code = [] ∧
      (expr code).length ≤ 11 * code.length + 1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire.expression inputs h

/-- Convenient sufficient estimates. The encoding theorems use the exact sizes. -/
theorem fits_of_sizes (h : Body F.entry (.int F.result) xs ws)
    (ht : 17 + (F.params .i32).length + (F.params .i64).length < 2 ^ 32)
    (he : 8 + name.utf8ByteSize < 2 ^ 32)
    (hc : 12 + 6 * F.locals.length + 11 * (Fold.flattenList xs).length < 2 ^ 32) :
    Fits F name (Fold.flattenList xs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire.fits_of_sizes h ht he hc

/-- The format limit on declared locals is separate from the reader limit. -/
theorem canonical_encode (h : Body F.entry (.int F.result) xs ws)
    (hf : Fits F name (Fold.flattenList xs)) (hl : F.locals.length < 2 ^ 32) :
    encodeModule? (F.core name (Fold.flattenList xs)) = .ok (canonical F name (Fold.flattenList xs)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire.canonical_encode h hf hl

/-- Characterize the entire equivalence class of representations of this module. -/
theorem normal_form (h : Body F.entry (.int F.result) xs ws)
    (hf : Fits F name (Fold.flattenList xs)) (hl : F.locals.length < 2 ^ 32) (b : ByteArray) :
    let code := Fold.flattenList xs
    Wasm.Binary.Core.canonical? b = some (canonical F name code) ↔
      Wasm.Binary.Core.Encodes b.data.toList (F.core name code) ∧ F.locals.length ≤ 50000 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire.normal_form h hf hl b

/-- Only re-encoding the recovered Core with the canonical encoder is asserted
here to reproduce the canonical input bytes. -/
theorem from_canonical (h : Body F.entry (.int F.result) xs ws)
    (hf : Fits F name (Fold.flattenList xs)) (hl : F.locals.length ≤ 50000) :
    let code := Fold.flattenList xs
    let bs := canonical F name code
    ∃ text p out, FromBytes ⟨bs.toArray⟩ (F.core name code) (F.ast name ws) text p out ∧
      (RoundTrip.compileCore p >>= encodeModule?) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire.from_canonical h hf hl

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Wire
