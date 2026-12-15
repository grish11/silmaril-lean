module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Binary

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Binary.MultiFnFrame
open Slots (Cursor advance edge leave start)

def blockBytes (a : Nat) (bs : List UInt8) := [2, 64] ++ Wire.loopBytes a bs ++ [11]

def bodyBytesAt (t : Trail) (c : Cursor) : Tree → List UInt8
  | .exit i => Wire.endBytes c.active (t.distance i)
  | .op a p => Wire.bytesOfPair (edge c a) ++ bodyBytesAt t (advance c a) p
  | .nest q p => blockBytes c.active (bodyBytesAt (.wrapped t) c q) ++ bodyBytesAt t (leave c (finish c q.layout)) p
  | .bare q p => Wire.loopBytes c.active (bodyBytesAt (.bare t) c q) ++ bodyBytesAt t (leave c (finish c q.layout)) p

abbrev bodyBytes := bodyBytesAt .base

def exprBytes (p : Tree) := blockBytes 0 (bodyBytes start p) ++ [0x20, 0, 0x21, 1, 11]

def CanWrite (p : Tree) := (codeContent (payload p) [exprBytes p]).length < 2 ^ 32
def stripped (p : Tree) : ByteArray := ⟨(shellBytes (payload p) [exprBytes p]).toArray⟩
def withNames (p : Tree) (o : Target.Output) : ByteArray :=
  ⟨(shellBytes (payload p) [exprBytes p] ++ nameSecBytes (Wire.names o)).toArray⟩

structure Encoded (p : Tree) (o : Target.Output) (b : ByteArray) : Prop where
  write : Binary.outputBytes o = .ok b
  grammar : Wasm.Binary.Core.Encodes b.data.toList (core p)
  coreRead : Wasm.Binary.Core.decode? b = some (core p) ↔ count p.layout ≤ 50000
  waxRead : count p.layout ≤ 50000 → ∃ d, Binary.Decode.decodeModule b = .ok d ∧
    d.output = o ∧ d.extras = [] ∧ d.outside = [] ∧ d.normalized = []

structure Rebuilt (text : String) (p : Tree) (m : Module Loc) (o : Target.Output) : Prop where
  parsed : Accepted text p m
  certified : Certified p m
  output : Pipeline.toOutput {} m = .ok o
  target : o.payload = payload p
  plain : Binary.moduleBytes o.payload = .ok (stripped p)
  encoded : Encoded p { payload := payload p } (stripped p)
  named : Wire.NamesFit o →
    Pipeline.compile {} text.toUTF8 = .ok (withNames p o) ∧ Encoded p o (withNames p o)

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
