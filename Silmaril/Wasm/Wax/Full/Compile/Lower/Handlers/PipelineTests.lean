module

import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms

/-! # The handlers check mode through the production pipeline

These tests compile Wax source with the production entry points, and nothing local:
* `parseString`;
* `Lower.lowerModule`, which elaborates with the registered `Elab.configWith`, so it
  includes `Handlers.checked`;
* `Resolve.module_` and `Binary.outputBytes`.

Each module's bytes are compared with `wax` v0.3.0 (`wax M.wax --validate -f wasm`), byte
for byte, `name` section included. The payload of each module in the Core profile is
also checked by the certified validator (`Bridge.validateCore?`, sound for Core 3.0
`ModuleValid`). The fixtures are `tests/wax-full/handlers/pipeline.wax` and
`legacy.wax`, and `tests/wax-full/handlers/check.sh` regenerates the bytes.

**What check position decides.** Upstream's `block_contents` elaborates a function's
trailing statement against the function's single result (`check_instruction`). An
unannotated `try` there takes that result (`annotate_omitted_block`):
* `b2` is a structured `try` whose arms leave values, the B2 case of `Handlers.Tests`;
* `tt` and `tc` are `try`s whose every branch diverges (`return`). Without the check
  mode they would get an empty block type, and the function would end without its `i32`.

**What is still not implemented.** The same structured `try` outside check position,
here as an unannotated `let` initializer, needs `trycatch_inference`. It is reported,
not given a different meaning.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.HandlersPipelineTests

meta section

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!
def hex (b : ByteArray) : String :=
  String.ofList (b.toList.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit x.toNat])

/-- Source to module bytes through the production pipeline, and whether the certified
Core validator accepts the payload. -/
def compile (src : String) : Except String (String × Bool) := do
  let m ← (parseString src).mapError fun _ => "parse error"
  let t ← lowerModule m
  let o ← Resolve.module_ {} t
  let bytes ← Binary.outputBytes o
  return (hex bytes, (Bridge.validateCore? o.payload).isSome)

def pipelineWax : String := "tag myexn(i32);
tag e0();
fn b2(k: i32) -> i32 { try { k; } catch { e0 => { 0; } } }
fn tt(k: i32) -> i32 { try { return 1; } catch [] }
fn tc(k: i32) -> i32 { try { return 1; } catch { _ => { return 2; } } }
"

-- `b2`, `tt` and `tc`: upstream's bytes, and a valid Core module. The bodies are
-- `block $join (result i32)` ladders and `try_table (result i32)`, as in upstream's WAT.
#guard compile pipelineWax == .ok ("0061736d01000000010d0360017f017f60017f006000000304030000000d0502000100020a38031500027f02401f7f0100010020000b0c010b41000b0b09001f7f0041010f0b0b1600027f02401f7f01020041010f0b0c010b41020f0b0b0055046e616d65010d03000262320102747402027463021003000100016b010100016b020100016b031f02000200046a6f696e01056361746368020200046a6f696e010563617463680b0c0200056d7965786e01026530", true)

-- A legacy `try` whose branches diverge, in the same position: `try (result i32)`.
-- Legacy exceptions are outside the certified Core validator's profile, so only the
-- bytes are compared.
#guard (compile "tag e0();
fn tl(k: i32) -> i32 { try_legacy { return 1; } catch { _ => { return 2; } } }
").map (·.1) == .ok "0061736d0100000001090260017f017f600000030201000d030100010a0e010c00067f41010f1941020f0b0b001b046e616d650105010002746c020601000100016b0b050100026530"

-- Outside check position the structured `try` still needs `trycatch_inference`, which is
-- reported as not implemented. (Upstream infers `i32` here.)
#guard match compile "tag e0();
fn g(k: i32) -> i32 { let x = try { k; } catch { e0 => { 0; } }; x; }
" with
  | .error m => (m.splitOn "trycatch_inference").length > 1
  | .ok _ => false

-- The production registry has the handlers check mode.
#guard Elab.config.checked.length == 3

end

end Silmaril.Wasm.Wax.Full.Lower.HandlersPipelineTests
