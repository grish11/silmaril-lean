module

public import Init.Data.Nat.Basic

/-! # Scalar storage on selected targets

Sizes and required alignments are measured in bytes. These tables describe
ordinary object fields or memory slots. See the scalar ABI guide for target
assumptions, exclusions and sources.
-/

@[expose] public section
namespace Silmaril.ScalarABI

/-- Three specific x86 ABIs. A data model alone does not determine alignment. -/
inductive Target where
  | i386SysV | x86_64SysV | win64
  deriving DecidableEq, Repr

/-- Storage shapes used by these tables. The type tags remain separate. -/
inductive Storage where
  | one | two | four | eight | eightAlignFour | sixteen
  deriving DecidableEq, Repr

def Storage.size : Storage → Nat
  | .one => 1
  | .two => 2
  | .four => 4
  | .eight | .eightAlignFour => 8
  | .sixteen => 16

def Storage.align : Storage → Nat
  | .eightAlignFour => 4
  | s => s.size

theorem Storage.positive (s : Storage) : 0 < s.align := by cases s <;> decide

def Target.wide : Target → Storage
  | .i386SysV => .eightAlignFour
  | .x86_64SysV | .win64 => .eight

def Target.pointer : Target → Storage
  | .i386SysV => .four
  | .x86_64SysV | .win64 => .eight

def Target.long : Target → Storage
  | .x86_64SysV => .eight
  | .i386SysV | .win64 => .four

/-- C integer ranks, plain char, real floating types and a void pointer. -/
inductive CScalar where
  | char | signedChar | unsignedChar
  | short | unsignedShort | int | unsignedInt | long | unsignedLong | longLong | unsignedLongLong
  | float | double | pointer
  deriving DecidableEq, Repr

def Target.c (t : Target) : CScalar → Storage
  | .char | .signedChar | .unsignedChar => .one
  | .short | .unsignedShort => .two
  | .int | .unsignedInt | .float => .four
  | .long | .unsignedLong => t.long
  | .longLong | .unsignedLongLong | .double => t.wide
  | .pointer => t.pointer

/-- GNU C `__int128` and `unsigned __int128`. Instances are target-specific. -/
inductive CInt128 where
  | signed | unsigned
  deriving DecidableEq, Repr

/-- Fixed-width numeric tags, independent of C rank. -/
inductive Scalar where
  | i8 | u8 | i16 | u16 | i32 | u32 | i64 | u64 | i128 | u128 | f32 | f64
  deriving DecidableEq, Repr

def Target.numeric (t : Target) : Scalar → Storage
  | .i8 | .u8 => .one
  | .i16 | .u16 => .two
  | .i32 | .u32 | .f32 => .four
  | .i64 | .u64 | .f64 => t.wide
  | .i128 | .u128 => .sixteen

/-- Rust scalar fields. Declaration-order layout examples use repr(C). -/
inductive RustScalar where
  | number (kind : Scalar)
  | bool | char | isize | usize
  deriving DecidableEq, Repr

def Target.rust (t : Target) : RustScalar → Storage
  | .number k => t.numeric k
  | .bool => .one
  | .char => .four
  | .isize | .usize => t.pointer

/-- WIT fixed scalar primitives stored in canonical ABI memory. -/
inductive WitScalar where
  | bool | char | s8 | u8 | s16 | u16 | s32 | u32 | s64 | u64 | f32 | f64
  deriving DecidableEq, Repr

def WitScalar.storage : WitScalar → Storage
  | .bool | .s8 | .u8 => .one
  | .s16 | .u16 => .two
  | .char | .s32 | .u32 | .f32 => .four
  | .s64 | .u64 | .f64 => .eight

/-- Natural linear-memory slots for full-width numeric Wasm loads and stores. -/
inductive WasmNumeric where
  | i32 | i64 | f32 | f64
  deriving DecidableEq, Repr

def WasmNumeric.storage : WasmNumeric → Storage
  | .i32 | .f32 => .four
  | .i64 | .f64 => .eight

/-- Natural alignment expressed as the exponent in a binary memory argument. -/
def WasmNumeric.alignLog2 : WasmNumeric → Nat
  | .i32 | .f32 => 2
  | .i64 | .f64 => 3

end Silmaril.ScalarABI
