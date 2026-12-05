module

public import Silmaril.Wasm.Wax.Parse.Defs
public import Silmaril.Wasm.Wax.Elab.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
public import Silmaril.Wasm.Tools.Print.Defs

@[expose] public section

/-! # Wax to WebAssembly binary and text

The executable maps of the Wax development, all reusing existing repository components:

* `toWasm : Wax.Module → Except String ByteArray` lowers (`Wax.lower`) and encodes with the
  certified binary encoder `Binaryen.Exe.encodeModule?` (sound for `Binary.Core.Encodes`).
* `toWat : Wax.Module → Except String String` prints those bytes with the `wasm-tools print`
  port `Tools.Print.printModule`, which reads its text back through the certified text
  parser and re-encodes it; the result is returned only when that check passes.
* `compileString`/`compileBytes` and `watOfString`/`watOfBytes` compose them with the
  parsers.

The binary has no custom sections: the reference compiler additionally writes a `name`
section, which is not part of the abstract module.
-/

namespace Silmaril.Wasm.Wax

/-- The binary of a lowered module (certified encoder). -/
def encodeLowered (w : Wasm.Module) : Except String ByteArray := do
  let bs ← Binaryen.Exe.encodeModule? w
  return ⟨bs.toArray⟩

/-- **AST → WebAssembly binary.** -/
def toWasm (m : Module) : Except String ByteArray := do
  encodeLowered (← lower m)

/-- The certified WAT text of a binary, in `wasm-tools print`'s layout. -/
def watOfWasm (b : ByteArray) (fold : Bool := false) : Except String String := do
  match Tools.Print.printModule { fold := fold } b with
  | .ok r => if r.certified then return r.text else throw "WAT read-back check failed"
  | .error _ => throw "the binary could not be printed"

/-- **AST → WebAssembly text.** -/
def toWat (m : Module) (fold : Bool := false) : Except String String := do
  watOfWasm (← toWasm m) fold

/-- **Text → binary**: parse Wax source text and compile it. -/
def compileString (s : String) : Except String ByteArray := do
  toWasm (← parseString s)

/-- **Bytes → binary**: strict UTF-8, parse, compile. -/
def compileBytes (b : ByteArray) : Except String ByteArray := do
  toWasm (← parseBytes b)

/-- **Text → WAT.** -/
def watOfString (s : String) (fold : Bool := false) : Except String String := do
  toWat (← parseString s) fold

/-- **Bytes → WAT.** -/
def watOfBytes (b : ByteArray) (fold : Bool := false) : Except String String := do
  toWat (← parseBytes b) fold

end Silmaril.Wasm.Wax
