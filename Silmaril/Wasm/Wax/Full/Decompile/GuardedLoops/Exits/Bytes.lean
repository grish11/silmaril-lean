module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Binary

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Binary.MultiFnFrame
open Slots (Cursor advance edge leave start)

def blockBytes (a : Nat) (bs : List UInt8) := [2, 64] ++ Wire.loopBytes a bs ++ [11]

def updateBytes (a : Nat) : List UInt8 :=
  [0x20] ++ Binary.uleb a ++ [0x20, 1, 0x6b, 0x21] ++ Binary.uleb a ++ [0x0c, 1]

def bodyBytesAt (t : Trail) (c : Cursor) : Tree → List UInt8
  | .step => updateBytes c.active
  | .exit i => Wire.endBytes c.active (t.distance i)
  | .before i p => ([0x20, 1, 0x0d] ++ Binary.uleb (t.distance i)) ++ bodyBytesAt t c p
  | .op a p => Wire.bytesOfPair (edge c a) ++ bodyBytesAt t (advance c a) p
  | .nest q p => blockBytes c.active (bodyBytesAt (.wrapped t) c q) ++ bodyBytesAt t (leave c (finish c q.layout)) p
  | .bare q p => Wire.loopBytes c.active (bodyBytesAt (.bare t) c q) ++ bodyBytesAt t (leave c (finish c q.layout)) p

abbrev bodyBytes := bodyBytesAt .base

def rootBytes (w : Root) (bs : List UInt8) :=
  match w with | .wrapped => blockBytes 0 bs | .bare => Wire.loopBytes 0 bs

def exprBytes (p : Tree) (w : Root := .wrapped) := rootBytes w (bodyBytes start p) ++ [0x20, 0, 0x21, 1, 11]

def CanWrite (p : Tree) (w : Root := .wrapped) := (codeContent (payload p w) [exprBytes p w]).length < 2 ^ 32
def stripped (p : Tree) (w : Root := .wrapped) : ByteArray := ⟨(shellBytes (payload p w) [exprBytes p w]).toArray⟩
def withNames (p : Tree) (o : Target.Output) (w : Root := .wrapped) : ByteArray :=
  ⟨(shellBytes (payload p w) [exprBytes p w] ++ nameSecBytes (Wire.names o)).toArray⟩

structure Encoded (p : Tree) (o : Target.Output) (b : ByteArray) (w : Root := .wrapped) : Prop where
  write : Binary.outputBytes o = .ok b
  grammar : Wasm.Binary.Core.Encodes b.data.toList (core p w)
  coreRead : Wasm.Binary.Core.decode? b = some (core p w) ↔ count p.layout ≤ 50000
  waxRead : count p.layout ≤ 50000 → ∃ d, Binary.Decode.decodeModule b = .ok d ∧
    d.output = o ∧ d.extras = [] ∧ d.outside = [] ∧ d.normalized = []

structure Rebuilt (text : String) (p : Tree) (m : Module Loc) (o : Target.Output) (w : Root := .wrapped) : Prop where
  parsed : Accepted text p m w
  certified : Certified p m w
  output : Pipeline.toOutput {} m = .ok o
  target : o.payload = payload p w
  plain : Binary.moduleBytes o.payload = .ok (stripped p w)
  encoded : Encoded p { payload := payload p w } (stripped p w) w
  named : Wire.NamesFit o →
    Pipeline.compile {} text.toUTF8 = .ok (withNames p o w) ∧ Encoded p o (withNames p o w) w

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
