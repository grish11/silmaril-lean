module

public import Silmaril.Wasm.Execution.VecInt.Defs
public import Silmaril.X86.Intrinsics.Words.Defs
public import Silmaril.X86.Features.Ext.SsePacked.Syntax

/-! # Standard Wasm and XMM packed integer add/subtract forms -/

public section

namespace Silmaril.X86.Intrinsics.WasmInt

open Wasm Datatype Features.SsePacked

/-- One row per register operation. Saturation is available only in bytes and words.
The first input is the old SSE destination, the second the source. -/
inductive Match : IntShape → VecIntBinOp → WordSize → Words.Op → PIntOp → Prop where
  | paddb : Match .i8x16 .add .byte .add .paddb
  | paddw : Match .i16x8 .add .word .add .paddw
  | paddd : Match .i32x4 .add .dword .add .paddd
  | paddq : Match .i64x2 .add .qword .add .paddq
  | psubb : Match .i8x16 .sub .byte .sub .psubb
  | psubw : Match .i16x8 .sub .word .sub .psubw
  | psubd : Match .i32x4 .sub .dword .sub .psubd
  | psubq : Match .i64x2 .sub .qword .sub .psubq
  | paddsb : Match .i8x16 (.addSat .signed) .byte (.addSat .signed) .paddsb
  | paddsw : Match .i16x8 (.addSat .signed) .word (.addSat .signed) .paddsw
  | paddusb : Match .i8x16 (.addSat .unsigned) .byte (.addSat .unsigned) .paddusb
  | paddusw : Match .i16x8 (.addSat .unsigned) .word (.addSat .unsigned) .paddusw
  | psubsb : Match .i8x16 (.subSat .signed) .byte (.subSat .signed) .psubsb
  | psubsw : Match .i16x8 (.subSat .signed) .word (.subSat .signed) .psubsw
  | psubusb : Match .i8x16 (.subSat .unsigned) .byte (.subSat .unsigned) .psubusb
  | psubusw : Match .i16x8 (.subSat .unsigned) .word (.subSat .unsigned) .psubusw

end Silmaril.X86.Intrinsics.WasmInt
