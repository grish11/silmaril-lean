module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
public import Silmaril.Wasm.Binary.Core.Decode
public import Silmaril.Wasm.Region.ByteMap.Equality.Thms

@[expose] public section

/-! # Wax full lowering, T7: byte-level entry points of the bridge

The module bridge (`Bridge.Module`) works on syntax. These are its byte-level entry
points, for the compiler and the decompiler:

* `encodeCore m l`: a Core module (with a layout) written by the Wax module writer
  (`Full.Compile.Binary.Module`);
* `decodeTarget b`: bytes read by the repository's certified Core decoder
  (`Binary.Core.decode?`, sound by `decode?_sound`), then embedded as a target module;
* `encodeChecked t`: a target module in the Core subset written by the Wax writer, and
  the bytes read back by the certified decoder, which must return exactly the module's
  Core projection (`moduleEq`).

They call the existing codecs and do not reimplement either. Structure (`Bridge.Module`)
and encoding are kept apart: the bridge theorems are about syntax, and these functions
add only the runs of the two codecs and the comparison.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

/-- Decidable equality of Core instruction sequences, from the total comparison of
`Region.ByteMap.Equality`. -/
def exprEq (a b : Wasm.Expr) : Bool := decide (a = b)

def elemModeEq : Wasm.ElemMode → Wasm.ElemMode → Bool
  | .passive, .passive | .declarative, .declarative => true
  | .active x o, .active y p => x == y && exprEq o p
  | _, _ => false

def dataModeEq : Wasm.DataMode → Wasm.DataMode → Bool
  | .passive, .passive => true
  | .active x o, .active y p => x == y && exprEq o p
  | _, _ => false

def listEq {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listEq f as bs
  | _, _ => false

/-- Structural equality of Core modules (`Wasm.Module` derives only `Repr`). -/
def moduleEq (m n : Wasm.Module) : Bool :=
  m.types == n.types && m.imports == n.imports && m.tags == n.tags &&
  listEq (fun g h => g.type == h.type && exprEq g.init h.init) m.globals n.globals &&
  m.memories == n.memories &&
  listEq (fun s t => s.type == t.type && exprEq s.init t.init) m.tables n.tables &&
  listEq (fun f g => f.type == g.type && f.locals == g.locals && exprEq f.body g.body)
    m.funcs n.funcs &&
  listEq (fun d e => d.bytes.data == e.bytes.data && dataModeEq d.mode e.mode) m.data n.data &&
  listEq (fun d e => d.type == e.type && listEq exprEq d.init e.init && elemModeEq d.mode e.mode)
    m.elems n.elems &&
  m.start == n.start && m.exports == n.exports

/-- A bridge failure as a message. -/
def NonRep.message (e : NonRep) : String := s!"not representable in Core syntax: {repr e}"

/-- A Core module and its layout, written by the Wax module writer. -/
def encodeCore (m : Wasm.Module) (l : Layout := Layout.plain m) : Except String ByteArray := do
  let t ← (toTargetModule m l).mapError NonRep.message
  Full.Binary.moduleBytes t

/-- Bytes read by the certified Core decoder and embedded with the plain layout (for the
decompiler: the result is a target module with the same Core meaning). -/
def decodeTarget (b : ByteArray) : Except String Target.Module := do
  let some m := Binary.Core.decode? b | throw "the Core decoder rejects the bytes"
  (toTarget m).mapError NonRep.message

/-- A target module in the Core subset, written by the Wax writer; the certified Core
decoder must read the bytes back as the module's Core projection. Custom sections (names,
code metadata, `target_features`) are skipped by the Core decoder, so this checks the Core
meaning of the bytes. The compact import section is not in the Core decoder's grammar: a
layout with import groups is rejected here. -/
def encodeChecked (t : Target.Module) : Except String ByteArray := do
  let (m, _) ← (toCoreModule t).mapError NonRep.message
  let b ← Full.Binary.moduleBytes t
  let some m' := Binary.Core.decode? b
    | throw "the Core decoder rejects the bytes the Wax writer produced"
  unless moduleEq m m' do throw "the Core decoder reads back a different module"
  pure b

end Silmaril.Wasm.Wax.Full.Bridge
