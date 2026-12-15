module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.ByteDefs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.ByteEntry

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame

open Wasm.Binary.Core (Encodes WithinLocalsLimit)

/-- The reader counts declared locals only. Parameters do not consume this limit. -/
theorem within (F : Frame) (name code) :
    WithinLocalsLimit (F.core name code) ↔ F.locals.length ≤ 50000 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.within F name code

theorem decode_iff (F : Frame) (name code) (b : ByteArray) :
    Wasm.Binary.Core.Decode.decodeModule b = .ok (F.core name code) ↔
      Encodes b.data.toList (F.core name code) ∧ F.locals.length ≤ 50000 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.decode_iff F name code b

/-- Every binary representation admitted by the Core grammar has the same
certified compile-back path, exactly within the reader's allocation limit. -/
theorem fromBytes_iff {F : Frame} (name : String) {xs ws}
    (h : Body F.entry (.int F.result) xs ws) (b : ByteArray) :
    let m := F.core name (Fold.flattenList xs)
    (∃ text p out, FromBytes b m (F.ast name ws) text p out) ↔
      Encodes b.data.toList m ∧ F.locals.length ≤ 50000 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.fromBytes_iff name h b

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame
