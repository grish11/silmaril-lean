module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.NumericDefs
public import Silmaril.Wasm.Binary.Core.Types
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Numeric

public section

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

/-- Name erasure fixes a numeric singleton and the bridge returns its exact Core type. -/
theorem normal (s : Signature) :
    Norm.recType (single s) = single s ∧ Bridge.toCoreRec (single s) = .ok (coreSingle s) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups.normal s

/-- Both ordered vectors fit a u32. No proposal forms are needed for the Core derivation. -/
theorem singleton (s : Signature) (hp : s.params.length < 2 ^ 32)
    (hr : s.results.length < 2 ^ 32) :
    Fits.recType (single s) ∧ Emits (Binary.recType (single s)) (sigBytes s) ∧
      (∀ F, Wasm.Binary.Core.RecType F (sigBytes s) (coreSingle s)) ∧
      (sigBytes s).length ≤ 11 + s.params.length + s.results.length :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups.singleton s hp hr

/-- The production writer emits the framed payload. At any in-bounds cursor the type
vector reader consumes exactly that prefix. Only the middle group needs name erasure. -/
theorem frame (pre post : List Signature) (hp : bounded pre) (hq : bounded post)
    (hn : pre.length + 1 + post.length < 2 ^ 32)
    {t : Target.BRecType} {bs : List UInt8} (ht : Fits.recType t) (he : Emits (Binary.recType t) bs) :
    Emits (Binary.vec Binary.recType (pre.map single ++ t :: post.map single))
      (frameBytes pre post bs) ∧
    Reads (vec recType "recursion group") (frameBytes pre post bs)
      (pre.map single ++ Norm.recType t :: post.map single) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups.frame pre post hp hq hn ht he

/-- A Core derivation for the middle bytes extends to the complete type vector
under the same proposal forms. This is independent of the extended writer. -/
theorem frame_core (pre post : List Signature) (hp : bounded pre) (hq : bounded post)
    (hn : pre.length + 1 + post.length < 2 ^ 32)
    {F : Wasm.Binary.Core.Forms} {t : Wasm.RecType} {bs : List UInt8}
    (hg : Wasm.Binary.Core.RecType F bs t) :
    Wasm.Binary.Vec (Wasm.Binary.Core.RecType F) (frameBytes pre post bs)
      (pre.map coreSingle ++ t :: post.map coreSingle) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups.frame_core pre post hp hq hn hg

end Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
