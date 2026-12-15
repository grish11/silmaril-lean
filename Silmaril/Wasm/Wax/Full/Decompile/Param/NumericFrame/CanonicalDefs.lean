module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Wire

open Wasm.Binaryen.Exe

/-- Only these opcodes occur in the integer body grammar. -/
def atom : Wasm.Instr → List UInt8
  | .localGet k => 0x20 :: encIdx k
  | .localSet k => 0x21 :: encIdx k
  | .call f => 0x10 :: encIdx f
  | .intConst t b => intTypeBase t 0x41 0x42 :: encS b.toInt
  | .intBinOp t o => [intTypeBase t (0x6A + intBinOff o) (0x7C + intBinOff o)]
  | _ => []

def expr (code : List Wasm.Instr) := code.flatMap atom ++ [0x0B]

def typeEntry (F : Frame) (t : Wasm.IntType) :=
  [0x60] ++ encU (F.params t).length ++ (F.params t).map (fun u => numTypeByte (.int u)) ++
    [1, numTypeByte (.int t)]

def types (F : Frame) := [2] ++ typeEntry F .i32 ++ typeEntry F .i64

def exports (name : String) := [1] ++ encU name.utf8ByteSize ++ name.toUTF8.data.toList ++ [0, 0]

/-- Run lengths preserve the order of declared local widths. -/
def runs : List Wasm.IntType → List (Nat × Wasm.IntType)
  | [] => []
  | t :: ts =>
    match runs ts with
    | [] => [(1, t)]
    | (n, u) :: rest => if t = u then (n + 1, t) :: rest else (1, t) :: (n, u) :: rest

def locals (ts : List Wasm.IntType) :=
  encU (runs ts).length ++ (runs ts).flatMap fun (n, t) => encU n ++ [numTypeByte (.int t)]

def body (F : Frame) (code : List Wasm.Instr) := locals F.locals ++ expr code

def codes (F : Frame) (code : List Wasm.Instr) :=
  [1] ++ encU (body F code).length ++ body F code

/-- Exact variable section sizes, excluding the section tag and size prefix. -/
structure Fits (F : Frame) (name : String) (code : List Wasm.Instr) : Prop where
  types : (Wire.types F).length < 2 ^ 32
  exports : (Wire.exports name).length < 2 ^ 32
  codes : (Wire.codes F code).length < 2 ^ 32

def framed (tag : UInt8) (bs : List UInt8) := [tag] ++ encU bs.length ++ bs

def canonical (F : Frame) (name : String) (code : List Wasm.Instr) :=
  header ++ framed 1 (types F) ++ framed 3 [1, (tyNum F.result).toUInt8] ++
    framed 7 (exports name) ++ framed 10 (codes F code)

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Wire
