module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.TypeSectionDefs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.NumericDefs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.TypeSection

public section

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

/-- Split a leading type section, retaining absolute offsets. The suffix may be
malformed. Its splitter error propagates unchanged. -/
theorem splitModule_typeSection (p rest : List UInt8) (hs : p.length < 2 ^ 32) :
    splitModule (header ++ frame (1, p) ++ rest) =
      (splitSections rest.length (8 + (frame (1, p)).length) rest).map
        (rawTypeSection 8 p :: ·) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.splitModule_typeSection p rest hs

namespace NumericGroups

/-- The writer frames the exact numeric-group payload. Before any ranked section,
the decoder installs the ordered type table and records section 1 at rank 0.
Only the middle group undergoes name erasure. -/
theorem typeSection (pre post : List Signature) (hp : bounded pre) (hq : bounded post)
    (hn : pre.length + 1 + post.length < 2 ^ 32)
    {t : Target.BRecType} {bs : List UInt8} (ht : Fits.recType t) (he : Emits (Binary.recType t) bs)
    (hs : (frameBytes pre post bs).length < 2 ^ 32) :
    Emits (Binary.sect 1 (Binary.vec Binary.recType (pre.map single ++ t :: post.map single)))
      (Binary.Decode.frame (1, frameBytes pre post bs)) ∧
    ∀ (off : Nat) (a : Acc), a.lastRank = none →
      a.known (rawTypeSection off (frameBytes pre post bs)) =
        .ok { a with lastRank := some 0, lastId := 1,
                     m := { a.m with types := pre.map single ++ Norm.recType t :: post.map single } } :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.NumericGroups.typeSection pre post hp hq hn ht he hs

end NumericGroups
end Silmaril.Wasm.Wax.Full.Binary.Decode
