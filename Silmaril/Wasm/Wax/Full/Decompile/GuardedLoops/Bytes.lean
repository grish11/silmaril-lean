module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Wire

open Silmaril.Wasm.Wax.Full.Binary MultiFnFrame
open Slots (Cursor advance edge leave start)

def bytesOfPair (p : Nat × Nat) : List UInt8 :=
  [0x20] ++ uleb p.1 ++ [0x21] ++ uleb p.2

def endBytes (a d : Nat) : List UInt8 :=
  [0x20, 1, 0x0d] ++ uleb d ++ [0x20] ++ uleb a ++ [0x20, 1, 0x6b, 0x21] ++ uleb a ++ [0x0c, 1]

def loopBytes (a : Nat) (bs : List UInt8) : List UInt8 :=
  [3, 64, 0x20] ++ uleb a ++ [4, 64] ++ bs ++ [11, 11]

def armBytes (c : Cursor) (d : Nat) : Plan → List UInt8
  | .exit => endBytes c.active d
  | .op a p => bytesOfPair (edge c a) ++ armBytes (advance c a) d p
  | .child q p => loopBytes c.active (armBytes c (d + 2) q) ++ armBytes (leave c (finish c q)) d p

def expression (p : Plan) : List UInt8 :=
  [2, 64] ++ loopBytes 0 (armBytes start 2 p) ++ [11, 0x20, 0, 0x21, 1, 11]

def CodeFits (p : Plan) := (codeContent (target p) [expression p]).length < 2 ^ 32

def bare (p : Plan) : ByteArray := ⟨(shellBytes (target p) [expression p]).toArray⟩

def names (o : Target.Output) := nameContentBytes o.metadata.names true

def NamesFit (o : Target.Output) := 5 + (names o).length < 2 ^ 32

def named (p : Plan) (o : Target.Output) : ByteArray :=
  ⟨(shellBytes (target p) [expression p] ++ nameSecBytes (names o)).toArray⟩


/-- The unlabelled if after each loop occupies the following preorder index. -/
def numbered (n : Nat) : List String → List (Nat × String)
  | [] => []
  | x :: xs => (n, x) :: numbered (n + 2) xs

def children : Plan → Nat
  | .exit => 0
  | .op _ p => children p
  | .child q p => children q + children p + 1

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Wire
