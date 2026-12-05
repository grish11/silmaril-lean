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

-- Repeated parameter names (`check_unique_param_names`) on every declaration path, each
-- checked against `wax` v0.3.0 (`-f wasm`): the reference rejects all six with "Several
-- parameters have the same name", at the repeated name (the byte offsets below are its
-- `line:col` positions), and accepts the controls with identical core sections.
def dupAt (src : String) (msg : String) : Bool :=
  match compile {} src.toUTF8 with
  | .error (.typing m) => m == msg
  | _ => false
#guard dupAt "fn f(x: i32, x: i32) -> i32 { x; }\n" "13-14: Several parameters have the same name 'x'."
#guard dupAt "tag t(a: i32, a: i32);\n" "14-15: Several parameters have the same name 'a'."
#guard dupAt "import \"env\" fn g(a: i32, a: i32);\n" "26-27: Several parameters have the same name 'a'."
#guard dupAt "import \"env\" { fn g(a: i32, a: i64); fn h(b: i32); }\n"
  "28-29: Several parameters have the same name 'a'."
#guard dupAt "import \"env\" { tag e(a: i32, a: i32); }\n" "29-30: Several parameters have the same name 'a'."
#guard dupAt "type ft = fn(a: i32, a: i32) -> i32;\n" "21-22: Several parameters have the same name 'a'."
-- Controls: distinct names on every path, and unnamed parameters, are accepted.
#guard (compile {} ("tag t(a: i32, b: i32);\nimport \"env\" { fn g(a: i32, b: i32); }\n" ++
  "type ft = fn(a: i32, b: i32) -> i32;\nfn f(a: i32, b: i32) -> i32 { a; }\n").toUTF8).toOption.isSome
#guard (compile {} "type ft = fn(i32, i32) -> i32;\ntag t(i32, i32);\n".toUTF8).toOption.isSome

-- The decompiler's entry point (`compileDecomp`): a `Module DecompInfo` carrying width
-- claims compiles to the same bytes as the source it came from, once the claims are
-- erased (contract v2).
def addSrc : String := "#[export = \"add\"]\nfn add(x: i32, y: i32) -> i32 { x + y; }\n"
#guard match frontEndString {} addSrc with
  | .ok m =>
    let claimed : Module DecompInfo := m.mapInfo fun l => { loc := l, expected := .contextual }
    (compileDecomp {} claimed).toOption.map hex == (compile {} addSrc.toUTF8).toOption.map hex &&
      (compile {} addSrc.toUTF8).toOption.isSome
  | .error _ => false

-- A syntax error is reported by the front end.
#guard match compile {} "fn f( {".toUTF8 with
  | .error (.parse _) => true
  | _ => false

end

end Silmaril.Wasm.Wax.Full.Pipeline.Tests
