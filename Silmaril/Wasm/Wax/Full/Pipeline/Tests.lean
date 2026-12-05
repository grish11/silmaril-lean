module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # End-to-end tests of the full pipeline

Wax source text in, WebAssembly binary out, compared byte for byte with the reference
compiler (`wax` v0.3.0, release `wax-linux-x86_64`, `wax p.wax -o p.wasm`). The `name`
section is included in the comparison.
-/

namespace Silmaril.Wasm.Wax.Full.Pipeline.Tests

meta section

def hex (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let d := "0123456789abcdef".toList
    String.ofList [d[x.toNat / 16]!, d[x.toNat % 16]!])

def run (src : String) : String :=
  match compile {} src.toUTF8 with
  | .ok b => hex b
  | .error e => "error: " ++ e.message

-- `#[export = "add"] fn add(x: i32, y: i32) -> i32 { x + y; }`
#guard run "#[export = \"add\"]\nfn add(x: i32, y: i32) -> i32 { x + y; }\n" ==
  "0061736d0100000001070160027f7f017f030201000707010361646400000a09010700200020016a0b0018046e616d6501060100036164640209010002000178010179"

-- An unresolved conditional cannot be emitted in binary: the reference's rejection
-- (`conditional/unresolved-binary`). As WAT it is not lowered yet, so it is unsupported.
#guard match compile {} "#[if(debug)] { fn f() {} }".toUTF8 with
  | .error (.resolve m) => m == "Conditional annotations cannot be emitted to the WebAssembly binary format."
  | _ => false
#guard match compileWat {} .wax "#[if(debug)] { fn f() {} }".toUTF8 with
  | .error (.unsupported "module" _) => true
  | _ => false
-- With `-D`, the conditional is resolved before lowering.
#guard match compile { defines := [("debug", .bool true)] } "#[if(debug)] { fn f() {} }".toUTF8 with
  | .ok _ => true
  | _ => false

-- A type error is a rejection, not unsupported.
#guard match compile {} "fn f() -> i32 { 1.5; }".toUTF8 with
  | .error (.typing _) => true
  | _ => false

-- The output is validated before it is written (`Validate.checkModule`, T5): exact
-- references validate with custom descriptors enabled, and are invalid without them.
def exactSrc : String := "type ft = fn(i32) -> i32;\nimport \"env\" { fn g: !ft; }\nfn rg() -> &!ft { g; }\n"
def cdOpts : Options := { features := [(.customDescriptors, true)] }
#guard match frontEndString cdOpts exactSrc with
  | .ok m => match toOutput cdOpts m with
    | .ok out => (validate true out).toOption.isSome && match validate false out with
      | .error (.invalid _) => true
      | _ => false
    | .error _ => false
  | .error _ => false

-- A syntax error is reported by the front end.
#guard match compile {} "fn f( {".toUTF8 with
  | .error (.parse _) => true
  | _ => false

end

end Silmaril.Wasm.Wax.Full.Pipeline.Tests
