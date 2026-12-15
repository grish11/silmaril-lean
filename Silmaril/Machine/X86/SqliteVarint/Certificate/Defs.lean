module

public import Silmaril.Machine.X86.SqliteVarint.Short.Defs

/-! A certificate has one rule per IMARK, in order. The IR under test is a
separate input. Offsets in unique space are measured in bytes. -/

@[expose] public section

namespace Silmaril.X86.SqliteVarint.Certificate

open Silmaril.Machine.Ghidra Silmaril.Machine.Ghidra.Varint

structure Rule where
  cells : Nat := 0
  orCopy : Bool := false
  deriving DecidableEq, Repr

def Rule.move (r : Rule) (i : Nat) := i + 8 * r.cells

/-- Check every packet and reject truncated or surplus certificates. -/
def packets {ι : Type} [DecidableEq ι] (edit : Rule → ι → ι) :
    List ι → List ι → List Rule → Bool
  | [], [], [] => true
  | i :: is, j :: js, r :: rs => decide (j = edit r i) && packets edit is js rs
  | _, _, _ => false

namespace Length

def node (r : Rule) : Varnode → Varnode
  | .u i n => .u (r.move i) n
  | a => a

def op (r : Rule) : Op → Op
  | .unary f d a =>
    if r.orCopy && f == .COPY then .binary .INT_OR (node r d) (node r a) (node r a)
    else .unary f (node r d) (node r a)
  | .binary f d a b => .binary f (node r d) (node r a) (node r b)
  | .CBRANCH pc a => .CBRANCH pc (node r a)
  | o => o

/-- Freeze the entire return packet, including the abstracted link read. -/
def edit (r : Rule) (i : Varint.Instr) : Varint.Instr :=
  if r = {} ∨ .RETURN .RIP ∈ i.ops then i else { i with ops := i.ops.map (op r) }

def check (image : List Byte) (candidate : List Varint.Instr) (cert : List Rule) : Bool :=
  decide (image = lengthImage) && packets edit code candidate cert

end Length

namespace CodecIR

def node (r : Rule) : Codec.Varnode → Codec.Varnode
  | .u i n => .u (r.move i) n
  | a => a

def op (r : Rule) : Codec.Op → Codec.Op
  | .unary f d a =>
    if r.orCopy && f == .COPY then .binary .INT_OR (node r d) (node r a) (node r a)
    else .unary f (node r d) (node r a)
  | .binary f d a b => .binary f (node r d) (node r a) (node r b)
  | .CBRANCH pc a => .CBRANCH pc (node r a)
  | .LOAD_RAM d a => .LOAD_RAM (node r d) (node r a)
  | .STORE_RAM a v => .STORE_RAM (node r a) (node r v)
  | o => o

/-- Freeze the entire return packet, including the abstracted link read. -/
def edit (r : Rule) (i : Codec.Instr) : Codec.Instr :=
  if r = {} ∨ .RETURN .RIP ∈ i.ops then i else { i with ops := i.ops.map (op r) }

def check (image : List Byte) (candidate : List Codec.Instr) (cert : List Rule) : Bool :=
  decide (image = codecImage) && packets edit Codec.code candidate cert

end CodecIR

end Silmaril.X86.SqliteVarint.Certificate
