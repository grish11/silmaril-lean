module

import Silmaril.Formats.Tar.Wire.Records

open Silmaril Silmaril.CReflect Silmaril.ScalarABI Silmaril.Formats.Tar.Wire

#synth HasPointerInfo Block
#synth PointerFree Block
#synth PointerMeta.Full Block CScalar
#synth PointerMeta.FullIn Target.win64 Block CScalar

example : PointerFree Block ∧ PointerMeta.Full Block CScalar :=
  ⟨inferInstance, inferInstance⟩
example : pointerInfo Block = .free := PointerFree.free Block
example : PointerFree (Vector Block 2) := inferInstance

example : CTypeLike Ustar CScalar := inferInstance
example : PointerMeta.Full V7 CScalar := inferInstance
example : PointerMeta.Full Sparse CScalar := inferInstance
example : PointerMeta.Full Ustar CScalar := inferInstance
example : PointerMeta.Full OldGNU CScalar := inferInstance
example : PointerMeta.Full SparseHeader CScalar := inferInstance
example : PointerMeta.Full Star CScalar := inferInstance
example : PointerMeta.Full StarIn CScalar := inferInstance

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

example : PointerMeta.FullIn abi V7 CScalar := inferInstance
example : PointerMeta.FullIn abi Sparse CScalar := inferInstance
example : PointerMeta.FullIn abi Ustar CScalar := inferInstance
example : PointerMeta.FullIn abi OldGNU CScalar := inferInstance
example : PointerMeta.FullIn abi SparseHeader CScalar := inferInstance
example : PointerMeta.FullIn abi Star CScalar := inferInstance
example : PointerMeta.FullIn abi StarIn CScalar := inferInstance
example : CTypeLikeIn abi Block CScalar := inferInstance
example : PointerMeta.FullIn abi Block CScalar := inferInstance
