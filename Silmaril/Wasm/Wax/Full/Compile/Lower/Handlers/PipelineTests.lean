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

**Outside check position** the same `try` infers its result (`trycatch_inference`), as
the last section checks.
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

/-! ## Outside check position: `trycatch_inference`

An unannotated structured `try` whose type is not given by its context infers its result.
It joins every value reaching its end: the body's completion, the last arm's completion,
and the branches to its label. Fixture `infer.wax`:
* `i1`: an unannotated `let` initializer;
* `i2`: the arm diverges;
* `i3`: the body diverges;
* `i4`: `br 't _` from an arm to the `try`'s label;
* `i5`: an arm whose payload is its result;
* `i7`: under `as i64_s`;
* `i8`: no value, as a statement;
* `i9`: under `+`.

The `try_table` and the `join` block take the inferred type. -/

#guard compile "tag myexn(i32);
tag e0();
fn i1(k: i32) -> i32 { let x = try { k; } catch { e0 => { 0; } }; x; }
fn i2(k: i32) -> i32 { let x = try { k; } catch { _ => { return 0; } }; x; }
fn i3(k: i32) -> i32 { let x = try { throw e0(); } catch { e0 => { 5; } }; x; }
fn i4(k: i32) -> i32 { let x = 't: try { k; } catch { myexn => { br 't _; } }; x; }
fn i5(k: i32) -> i32 { let x = try { k; } catch { myexn => { } }; x; }
fn i7(k: i32) -> i64 { let x = try { k; } catch { e0 => { 7; } } as i64_s; x; }
fn i8(k: i32) { try { nop; } catch { e0 => { } }; }
fn i9(k: i32) -> i32 { (try { 1; } catch { e0 => { 2; } }) + k; }
" == .ok ("0061736d0100000001120460017f017f60017f017e60017f0060000003090800000000000102000d0502000200030ad401081b01017f027f02401f7f0100010020000b0c010b41000b210120010b1b01017f027f02401f7f01020020000b0c010b41000f0b210120010b1b01017f027f02401f7f0100010008010b0c010b41050b210120010b1b01017f027f027f1f7f0100000020000b0c010b0c000b210120010b1901017f027f027f1f7f0100000020000b0c010b0b210120010b1c01017e027f02401f7f0100010020000b0c010b41070bac210120010b1200024002401f4001000100010b0c010b0b0b1800027f02401f7f0100010041010b0c010b41020b20006a0b00eb01046e616d650121080002693101026932020269330302693404026935050269370602693807026939023b08000200016b010178010200016b010178020200016b010178030200016b010178040200016b010178050200016b010178060100016b070100016b037608000200046a6f696e01056361746368010200046a6f696e01056361746368020200046a6f696e01056361746368030200017401056361746368040200046a6f696e01056361746368050200046a6f696e01056361746368060200046a6f696e01056361746368070200046a6f696e010563617463680b0c0200056d7965786e01026530", true)

-- Exits whose types have no common supertype are rejected, as upstream rejects them
-- (`infer-reject.wax`).
#guard match compile "tag myexn(i32);
tag e0();
fn i6(k: i32) -> i32 { let x = try { k; } catch { e0 => { 1.5; } }; 0; }
" with
  | .error _ => true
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
