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

/-! ## Continuation ascriptions (`cont_cast_target`)

`e as &k` with a target in the continuation hierarchy is a compile-time ascription:
accepted exactly when the operand's type is already a subtype of the target, and lowered
to the operand alone. The handlers lane owns it; the gc lane declines it. Fixtures
`ascribe-upcast.wax` (the corpus case `stack-switching/upcast_resume.wax`), `ascribe.wax`
and `ascribe-downcast.wax` (`stack-switching/reject_cont_downcast.wax`). Stack switching is
outside the certified Core validator's profile, so only the bytes are compared. -/

-- An upcast selects the supertype's `resume` immediate (`resume $k0`) without a cast.
#guard (compile "// An upcast ascription selects the supertype's resume immediate without emitting a cast.
type ft0 = open fn(i32) -> i32;
type k0 = open cont ft0;
type ft1 : ft0 = fn(i32) -> i32;
type k1 : k0 = cont ft1;

#[export = \"upcast\"]
fn upcast(c: &k1, x: i32) -> i32 { (c as &k0).resume(x); }
").map (·.1) == .ok "0061736d01000000012005500060017f017f50005d004f010060017f017f4f01015d02600264037f017f03020104070a010675706361737400000a0b01090020012000e301000b0030046e616d6501090100067570636173740209010002000163010178041304000366743001026b30020366743103026b31"

-- Identity, widening to `&?cont`, and `null as &?k` (`ref.null $k`).
#guard (compile "type ft = fn() -> i32;
type k = cont ft;
fn same(c: &k) -> i32 { (c as &k).resume(); }
fn widen(c: &k) -> &?cont { c as &?cont; }
fn nul() -> &?k { null as &?k; }
").map (·.1) == .ok "0061736d010000000118056000017f5d0060016401017f60016401016860000163010304030203040a130307002000e301000b040020000b0400d0010b0031046e616d65011303000473616d650105776964656e02036e756c020b02000100016301010001630408020002667401016b"

-- A downcast is rejected with upstream's message: there is no runtime continuation cast.
#guard match compile "// A downcast to a continuation type is rejected: there is no runtime continuation cast.
type ft = fn() -> i32;
type k = cont ft;
#[export = \"f\"]
fn f(c: &?cont) -> i32 { (c as &k).resume(); }
" with
  | .error m => (m.splitOn "A cast to a continuation type is a compile-time ascription").length > 1
  | .ok _ => false

/-! ## Catch arms that use the payload through `_` (stack holes, #7917)

A catch arm is entered with the caught values on the stack, and `_` takes them:
* `myexn => { _ = _; br 't 0; }` drops the payload, and `_ & => { throw_ref _; }` rethrows;
* `myexn => { br 't _; }` branches with the payload;
* `myexn & => { let r: &exn = _; _ = _; r; }` binds the `&exn` above the payload;
* in a legacy handler, `myexn => { _; }` returns the payload.

Fixtures `holes.wax` and `holes-legacy.wax`; the bytes are upstream's. -/

-- The structured forms: upstream's bytes, and a valid Core module.
#guard compile "tag myexn(i32);
tag e0();
fn h_rethrow(k: i32) -> i32 { 't: try i32 { k; } catch { myexn => { _ = _; br 't 0; } _ & => { throw_ref _; } } }
fn h_br(k: i32) -> i32 { 't: try i32 { k; } catch { myexn => { br 't _; } } }
fn h_ref(k: i32) -> &exn { 't: try &exn { throw e0(); } catch { myexn & => { let r: &exn = _; _ = _; r; } } }
" == .ok ("0061736d0100000001190560017f017f60017f0164696000027f646960017f006000000304030000010d0502000300040a55031f00027f026469027f1f7f02000000030120000b0c020b1a41000c010b0a0b0b1500027f027f1f7f0100000020000b0c010b0c000b0b1d0101646902646902021f64690101000008010b0c010b21011a20010b0b0073046e616d650119030009685f72657468726f770104685f62720205685f726566021303000100016b010100016b020200016b010172032e030003000174010763617463685f31020563617463680102000174010563617463680202000174010563617463680b0c0200056d7965786e01026530", true)

-- The legacy handler: upstream's bytes (legacy exceptions are outside the Core profile).
#guard (compile "tag myexn(i32);
tag e0();
fn h_legacy(k: i32) -> i32 { try_legacy i32 { k; } catch { myexn => { _; } _ => { 0; } } }
").map (·.1) == .ok "0061736d01000000010d0360017f017f60017f00600000030201000d0502000100020a0e010c00067f200007001941000b0b0028046e616d65010b010008685f6c6567616379020601000100016b0b0c0200056d7965786e01026530"

-- The production registry has the handlers check mode.
#guard Elab.config.checked.length == 3

end

end Silmaril.Wasm.Wax.Full.Lower.HandlersPipelineTests
