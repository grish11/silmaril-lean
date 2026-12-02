# DASL assembly function types, content-linked function bags, and extensible basic IR (v1)

This note specifies the v1 DASL representations for assembly function types,
content-linked function bags, and an extensible basic IR envelope over
canonical DRISL CBOR (`Silmaril.Formats.Dasl.Wire`), together with their
soundness theorems and pinned SQLite 3.54.1 fixtures.

## Inventory and dependency boundaries

This development reuses the repository's existing DASL, DRISL, and FunctionBag
foundations without introducing duplicate dialect namespaces or dependency
inversions:

| Layer | Reused modules | New modules | Region / dependency scope |
| --- | --- | --- | --- |
| Canonical wire & CIDs | `Silmaril.Formats.Dasl.Defs`, `Encode.Thms`, `Wire.Canonical.Thms`, `Cbor.Drisl.Cid.Defs`, `Resolve.Defs`, `CallGraph.Defs` | `Silmaril.Formats.Dasl.AsmFuncType.{Defs,Thms}`, `BasicIr.{Defs,Thms}`, `FunctionBag.{Defs,Thms,Examples}` | `Formats` (`Prelude`, `Semantics`, `Numeric`, `Logic`, `Formats` — **no** `Crypto`, `Machine`, `Elf`, `X86`, or `Project`) |
| SHA-256 CID instantiation | `Silmaril.Crypto.SHA256` | `Silmaril.Formats.Dasl.FunctionBag.Sha256.Defs` | `Formats` + `Crypto` (mirrors `CallGraph.Refinement`) |
| Semantic bag model | `Silmaril.Semantics.FunctionBag.Defs` | `BagManifest.toShape`, `ResolvedBag.toFunctionBag`, `bagManifest_wf_toShape_valid` | `Formats` → `Semantics` (already permitted by `regions.toml`) |
| SQLite corpus fixtures & proof bridges | `SqliteAssembly.Checks`, `SqliteBufferLeaves.Defs`, `SqliteTranslationRecord.Defs`, `SqliteJulianDay.Bag.Call.Defs`, `X86.PureLeaf.Canonical.Defs`, `X86.BufferLeaf.IR.Thms` | `Silmaril.Elf.Corpus.SqliteDaslBag.{Defs,Thms}`, `Silmaril.Proofs.Elf.Corpus.SqliteDaslBag.Basic` | `Elf` (completely isolated from `Formats`) |
| Independent wire checker | — | `scripts/check-dasl-function-bag.py` | Pure Python 3 (independent DRISL CBOR + Tag-42 CID + SHA-256) |

`Silmaril.X86.Assembly.Block` (open PR #6753) and the frozen replay ledger
(`tools/sqlite-replay-ledger/first-milestone.json`) are intentionally untouched.

## Conceptual boundaries

### 1. ABI signature vs storage bindings vs unchecked annotations

`silmaril/asm-func-type/v1` (`Silmaril.Formats.Dasl.AsmFuncType.FuncType`)
strictly separates three concerns:

1. **Abstract value signature (`TypeSig`)**: parameter types and return value
   types (`i8`, `i16`, `i32`, `i64`, `bool`, `ptr`), completely independent of
   registers, stack offsets, or calling conventions.
2. **Concrete machine ABI binding (`AbiBinding`)**: calling convention
   (`sysv64`), explicit parameter and return storage locations
   (`BindingLoc.reg r widthBits` or `BindingLoc.stack offsetBytes widthBits`),
   strictly sorted `clobbered` and `preserved` register sets, `clobbersFlags`,
   `memoryEffect` (`none`, `read-only`, `read-write`), and `stackEffect`
   (`return-slot-only`, `frame-bytes maxBytes`).
3. **Optional annotations (`Annotation`)**: non-checked key/value metadata
   (keys non-empty and strictly sorted). Consumers must never treat annotations
   as checked semantic or ABI facts.

`FuncType.WF` (decided by `FuncType.check` with `check_iff`) enforces arity
agreement, storage width compatibility, prohibition of `rsp` as a value binding
register, distinct parameter/return locations, canonical `RegId.rank` order,
disjointness of `clobbered` and `preserved`, and that no return register is
simultaneously declared `preserved`.

### 2. Type vs function object vs implementation vs untrusted claims

- **Type** (`silmaril/asm-func-type/v1`): interface and ABI contract only; no
  symbol name, code bytes, ELF coordinates, or claims.
- **Per-function object** (`silmaril/asm-function/v1`, `FunctionObj`): separates
  - `id : LogicalId` — manifest-scoped `(owner, slot)` identity (not a symbol
    spelling and not a placement address),
  - `funcType : FuncType` — checked ABI/type interface,
  - `provenance : Option SymbolProvenance` — optional raw ELF symbol spelling,
    64-hex artifact SHA-256, section index, virtual/section-relative address,
    file offset, byte size, and file kind (`executable` / `shared` /
    `relocatable`),
  - `impl : ImplBody` — exact implementation/body, explicitly discriminating
    `machine-bytes`, `ir`, `paired` (both exact machine bytes and an
    `IrEnvelope`), and `opaque`,
  - `claims : List ClaimRef` — **untrusted metadata** pointing to external
    theorems or translation-record CIDs; format decoding and bag resolution
    never validate claims.

When `impl` carries an `IrEnvelope`, `FunctionObj.WF` checks that `env.WF`
holds and `env.sig = funcType.typeSig` (value-level signature agreement between
the assembly type and the IR envelope). When both `provenance` and machine
bytes are present, `FunctionObj.WF` checks `bytes.size = provenance.size`.

### 3. Function bag manifest, content links, and cycles

`silmaril/function-bag/v1` (`BagManifest`) separates stable logical names and
ports from content-addressed function objects:

- `members`: strictly sorted by `LogicalId`, pairing each logical ID with its
  `declaredType : FuncType` and a canonical DRISL Tag-42 object CID link
  (`Link.obj cid`, codec `0x71`) to the complete per-function
  `silmaril/asm-function/v1` DASL object.
- `wires`: internal call-graph edges `[callerId, siteOffset, targetId, kind]`
  addressing functions **by `LogicalId`**, never by embedding callee CIDs inside
  caller `FunctionObj`s. Mutually recursive and self-recursive functions
  therefore form cycles in `BagManifest.wires` while the DASL `Store` object
  link graph remains a strictly acyclic depth-1 DAG (`manifest -> members`,
  proved by `depthOne_store_depends_acyclic` and instantiated on a 2-cycle plus
  self-loop in `Examples.cyclicBag_object_links_acyclic`).
- `imports` and `exports`: strictly ordered unique port names with typed
  interfaces. `BagManifest.WF` enforces that every export's `exportedType`
  equals its target member's `declaredType`, and projects directly to a valid
  `Silmaril.Semantics.FunctionBag.Shape` (`bagManifest_wf_toShape_valid`).
- `residual`: explicit untranslated material with optional raw-blob CID links
  (`Link.blob cid`, codec `0x55`).

### 4. Three distinct verification layers

| Layer | Checked by | What it guarantees | What it does **not** guarantee |
| --- | --- | --- | --- |
| **1. Schema & graph validity** | `wireDecode?`, `FuncType.WF`, `IrEnvelope.WF`, `FunctionObj.WF`, `BagManifest.WF`, `bagManifest_wf_toShape_valid` | Canonical DRISL syntax, version tags, arities, disjoint register sets, sorted unique IDs/ports, wire/export endpoint membership, projection to `Semantics.FunctionBag.Shape.Valid`. | That referenced CIDs exist in a store, that bytes match CIDs, or that code executes as claimed. |
| **2. Store resolution & CID integrity** | `resolveBag`, `resolveBag_sound`, `Sha256.resolveBag_sound` | Under `.decodeOnly`: codec `0x71`, presence, canonical DRISL decode, `FunctionObj.WF`, `fn.id = entry.id`, `fn.funcType = entry.declaredType`, export interface agreement, and IR dialect policy check. Under `Sha256.integrityPolicy`: additionally `entry.target = objectCid bytes` (exact FIPS 180-4 SHA-256 equality). | Cryptographic collision resistance (not axiomatized), ELF loader binding, or x86/IR execution equivalence. |
| **3. Execution semantics & proof bridges** | Separate bridges (`SqliteDaslBag.Thms`, `SqliteLeafSeam.Thms`, `SqliteJulianDay.Thms`, `BufferLeaf.IR.Thms`) | Projection from decoded DASL IR to `PureLeaf.Canonical.Expr`, `BufferLeaf.IR.Body`, and universal equivalence of `validJulianDayCfg` to `SqliteJulianDay.result` over all `BitVec 64`. | Does not validate untrusted `ClaimRef` strings automatically; each proof bridge is proved in Lean. |

## Version, namespacing, critical-extension, and opaque policy

All top-level DASL envelopes use the repository's inline canonical array
convention `[versionTag, body]` under the `silmaril/` namespace:

- `silmaril/asm-func-type/v1`
- `silmaril/ir/v1`
- `silmaril/asm-function/v1`
- `silmaril/function-bag/v1`

**Strict rejection rules:**

1. **Unknown version or enum tags**: decoders reject any unrecognized top-level
   version tag, calling convention, register name, memory/stack effect, call
   kind, or IR op tag (`none` / `.error`).
2. **IR dialect extensibility without envelope changes**:
   `IrEnvelope` has shape
   `["silmaril/ir/v1", [dialectTag, profileVersion, typeSig, criticalExts, payload, annotations]]`,
   where `payload : Shallow Wire.Cid`. New dialects register a `DialectSpec`
   with a namespaced `tag`, `profileVersion`, `supportedCritical`, payload
   `TotalCodec`, and decidable `WF` without altering `IrEnvelope` or its wire
   codec (demonstrated by `Examples.toyConstDialect` / `toyDialect_wire_roundtrip`).
3. **Critical extensions (`criticalExts`)**: every tag listed in `criticalExts`
   must be recognized by the target dialect's `supportedCritical` list; any
   unknown critical extension is rejected with `.unsupportedCriticalExt ext`
   (`dialect_rejects_unknown_critical`).
   - `silmaril/ir/scalar-expr/v1` supports `pure-no-mem/v1` (forbids `load-le32`).
   - `silmaril/ir/scalar-cfg/v1` supports `acyclic/v1` (enforces strictly
     increasing block IDs on all branch targets).
4. **Explicit opaque/unsupported policy**:
   `silmaril/ir/opaque/v1` carries `[reason, sourceDialect]`. It is always
   rejected under `DecodePolicy.strict` (`decodeIr_strict_rejects_opaque`) and
   admitted only when a caller explicitly opts into `DecodePolicy.allowOpaque`.

## Concrete serialized examples (pinned SQLite 3.54.1)

### Example 1: `sqlite3_threadsafe` (`silmaril/asm-function/v1`)

Canonical DASL value (`534` DRISL bytes, SHA-256 CID
`bafyreih5v53r55idq22z3mh6obzhftlh5n3pvmwhn4znwfp3ch577pvyvq`):

```text
["silmaril/asm-function/v1", [
  [0, 2854],
  [[[], ["i32"]],
   ["sysv64", [], [["reg", "rax", 32]], ["rax"],
    ["rbx","rcx","rdx","rsi","rdi","rbp","rsp","r8","r9","r10","r11","r12","r13","r14","r15"],
    false, "none", ["return-slot-only"]],
   [["sqlite-profile", "gcc-Og-leaf"]]],
  ["some", ["2b814a220b3efbee1e00954ff6dc8e932e49297aeca0b9edce95d7bc5d7517a6",
            "sqlite3_threadsafe", 26, 117550, 117550, 6, "shared"]],
  ["paired", "x86_64", h'b801000000c3', false,
    ["silmaril/ir/v1", [
      "silmaril/ir/scalar-expr/v1", 1, [[], ["i32"]], ["pure-no-mem/v1"],
      ["const-i32", 1], []]]],
  [["lean-theorem/v1", "Silmaril.Elf.Corpus.SqliteLeafSeam.og_threadsafe_of_exeLoaded",
    null, "FirstReturn + Open9 + CLI.X86Linux from Dyn.ExeLoaded"]],
  []
]]
```

### Example 2: `ogLeafPairBag` (`silmaril/function-bag/v1`)

Links `sqlite3Get4byte` (`(0, 1294)`, `bafyreibteodd23teogfcrebpwyaqruuqx4jlo6decwhwshpigklbwke7wy`,
`545` bytes) and `sqlite3_threadsafe` (`(0, 2854)`,
`bafyreih5v53r55idq22z3mh6obzhftlh5n3pvmwhn4znwfp3ch577pvyvq`, `534` bytes) via
canonical DRISL Tag-42 object links (`d82a58250001711220...`). The manifest
itself serializes to `1076` bytes with CID
`bafyreicaqyx4ublngnygbe6t4va2lrckssjlnuy3twxwyx4sv6nqs5v2li`.

Prefix of canonical DRISL CBOR hex for `ogLeafPairBag`:

```text
82 7818 "silmaril/function-bag/v1"
   88 7818 "sqlite-3541-og-leaf-pair"
      82 64 "some" 83 7840 "2b814a22...517a6" ...
      82 [ member (0, 1294) ..., tag(42, 00 || 01 71 12 20 3323863d...1b289fb6) ]
         [ member (0, 2854) ..., tag(42, 00 || 01 71 12 20 fdaf771e...ffbeb8ac) ]
      80 80 82 [ exports ... ] 80 81 [ annotations ... ]
```

### Example 3: `julianDayCallBag` (`computeYMD` → `validJulianDay`)

Mirrors the verified flattened ET_REL cut `SqliteJulianDay.Bag.Call.link.flatten`:
- `validJulianDay` (`(0, 25)`, CID
  `bafyreibfdxns4hyzmcaqm4j2adr4ywphzzmaxgcrobu5cabzyra76pjo74`, `545` bytes)
  uses a 3-block acyclic `silmaril/ir/scalar-cfg/v1` SSA body with critical
  extension `acyclic/v1` (entry block `0` checks `ule w64 v0 0x1a6401072fdff`
  and branches to block `1` returning `1` or block `2` returning `0`), proved
  equal to `SqliteJulianDay.result` for all `BitVec 64`
  (`validJulianDayCfg_eval_eq_result`).
- `computeYMD` (`(1, 1079)`, CID
  `bafyreiddzi3bcrldzktzenr64h3zsfdsp4sqwgctquwindya7lukxi3dpq`, `458` bytes)
  uses `silmaril/ir/opaque/v1` because only its `+0x1d` call window is
  translated. Accordingly, `julianDayCallBag` (`1008` bytes, CID
  `bafyreifqqrq26omavj7zwkyfmkxacyspzjnjl3cuwi3ah3gif44nfvxb24`) resolves under
  `DecodePolicy.allowOpaque` and is rejected under `DecodePolicy.strict`.

## Reproduce checks

```sh
lake build --wfail \
  +Silmaril.Formats.Dasl.AsmFuncType.Thms \
  +Silmaril.Formats.Dasl.BasicIr.Thms \
  +Silmaril.Formats.Dasl.FunctionBag.Thms \
  +Silmaril.Formats.Dasl.FunctionBag.Examples \
  +Silmaril.Formats.Dasl.FunctionBag.Sha256.Defs \
  +Silmaril.Elf.Corpus.SqliteDaslBag.Thms

python3 -I scripts/check-dasl-function-bag.py --check-lean
```

## Documented limitations and roadmap

1. **Calling conventions & registers**: v1 covers x86-64 System V GPRs and
   stack bindings (`sysv64`); XMM/YMM vector registers, floating-point returns,
   AArch64/RISC-V ABIs, and variadic conventions are deferred to future
   versioned extensions.
2. **IR dialect scope**: `scalar-expr/v1` and `scalar-cfg/v1` cover tiny pure
   and single-word read leaves plus block-argument scalar CFGs. They do not
   model general heap memory aliasing, arbitrary calls inside IR, or universal
   LLVM/MLIR/VEX semantics.
3. **Proof/translation record metadata**: `ClaimRef` supports optional
   `Link Wire.Cid` targets so future v2 bags can link directly to content-addressed
   `silmaril/translation-record/v1` objects, but claim verification remains
   external to `resolveBag`.
4. **IR signature matching & placement vs identity**: v1 checks exact
   value-level `TypeSig` equality between `FuncType` and `IrEnvelope`, and exact
   `FuncType` equality between bag manifests, exports, and resolved
   `FunctionObj`s. Subtyping/effect-weakening at call sites and separating
   placement maps into a companion link-witness DASL object are left for future
   revisions.
5. **Wire encodability**: `Wire.renderBounded?` checks CBOR length bounds
   (`< 2^64`) and valid link tags before encoding; unbounded arbitrary trees
   outside those bounds return `none`.
