module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.StructPair.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

/-- A final struct with one immutable nullable field. Concrete heap indices use s33. -/
def memberBytes (i : Nat) : List UInt8 := [0x5f, 1, 0x63] ++ sleb i ++ [0]

/-- One explicit recursion group. Its first member refers forward and its second back. -/
def pairBytes (base : Nat) : List UInt8 :=
  [0x4e, 2] ++ memberBytes (base + 1) ++ memberBytes base

def typesPayload (pre post : List Signature) : List UInt8 :=
  frameBytes pre post (pairBytes pre.length)

def typesBytes (pre post : List Signature) : ByteArray :=
  ⟨(header ++ Decode.frame (1, typesPayload pre post)).toArray⟩

def typesModule (pre post : List Signature) : Target.Module :=
  { types := Validate.StructPair.types pre post (pre.length + 1) pre.length }

/-- Two u32 vector counts and a function tag contribute at most eleven bytes. -/
def signaturesBound (ss : List Signature) : Nat :=
  (ss.map fun s => 11 + s.params.length + s.results.length).sum

/-- Five bytes for the group count and at most twenty for the struct pair. -/
def payloadBound (pre post : List Signature) : Nat :=
  25 + signaturesBound pre + signaturesBound post

end Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups
