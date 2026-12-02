# Checked DASL-bag-to-execution seam for pinned SQLite artifacts

This seam connects canonical DRISL function-bag wire bytes and SHA-256
content-addressed stores (`Silmaril.Formats.Dasl.FunctionBag.Sha256`) directly
to the repository's existing ELF, x86-64, IR, and `Semantics.FunctionBag`
execution proofs. It adds no new DASL schema, duplicates no machine semantics,
and keeps unresolved imports, opaque bodies, and environmental premises
explicit.

- **Definitions:** [`Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Defs.lean`](../../Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Defs.lean)
- **Theorems:** [`Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Thms.lean`](../../Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Thms.lean)
- **Proofs:** [`Silmaril/Proofs/Elf/Corpus/SqliteDaslBag/Seam.lean`](../../Silmaril/Proofs/Elf/Corpus/SqliteDaslBag/Seam.lean)
- **Positive replays & fail-closed negative checks:** [`Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Checks.lean`](../../Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Checks.lean)

## Reusable checked seam primitives

All wire entry points go through `decodeAndResolveSha256`, which parses
canonical DRISL bytes via `BagManifest.checkedWireDecode?` and resolves every
member against the caller's `ByteStore` under **mandatory**
`Sha256.integrityPolicy` (never silently `.decodeOnly`):

| Primitive | Soundness theorem | What it enforces |
| --- | --- | --- |
| `decodeAndResolveSha256` | `decodeAndResolveSha256_sound` | Canonical DRISL bag decode, `BagManifest.WF`, `toShape.Valid`, and `resolveBag Sha256.integrityPolicy (some irPolicy)`. |
| `checkStrictPairedMember` | `checkStrictPairedMember_sound` | Member resolved by exact SHA-256 CID, exact `FuncType` (ABI/registers/effects), `.paired .x86_64` with `hasRelocations = false`, exact machine bytes, and `.strict` IR decoding (`decodeIr .strict`). Ignores `ClaimRef` strings completely. |
| `checkOpaqueCaller` | `checkOpaqueCaller_sound` | Partial-cut caller resolved by exact SHA-256 CID with expected `FuncType` and explicit `silmaril/ir/opaque/v1` payload (never admitted as behavioral evidence). |
| `checkOpenImport` | `checkOpenImport_sound` | Unresolved import remains explicitly present in `manifest.imports` and no wire in `manifest.wires` originates at its `(caller, site)`. |
| `checkAmbientExport` | `checkAmbientExport_sound` | Named ambient export (`fromSite = none`) matches target ID, symbol, and `FuncType`. |

## Proved composed theorems

### 1. Linked caller/callee cut: `computeYMD -> validJulianDay` (`julianDay_dasl_cut_exec_sound`)

Given canonical `bagWire : ByteArray`, `store : ByteStore`,
`checkJulianDayCutWire bagWire store = .ok witness`, ET_REL binding
`SqliteJulianDay.Bag.Call.Bound raw`, machine entry
`SqliteJulianDay.Bag.Call.Ready raw pre`, and any `tailEffects`, the theorem
proves simultaneously:

1. **Content-addressed resolution**: `bagWire` decodes to `witness.manifest`
   with `WF` and `toShape.Valid`; `validJulianDay` resolves via exact FIPS
   180-4 SHA-256 CID with exact 20-byte machine code (`SqliteJulianDay.object.body`),
   `hasRelocations = false`, `sysvI64ToI32Pure`, and strict acyclic
   `validJulianDayCfg`; `computeYMD` resolves via exact SHA-256 CID with an
   explicit `.opaque` body.
2. **Cut & open-import coherence**: `witness.manifest.toShape.wires` equals
   `(SqliteJulianDay.Bag.Call.link (stackSlot pre) tailEffects).flatten.wires`,
   `"computeYMD+0x12b:datetimeError"` stays explicitly open in
   `witness.manifest.toShape.imports` with no internal wire at
   `(computeYMDId, 0x12b)`, and `"validJulianDay"` is exported ambiently.
3. **Composed linked execution & resolved DASL CFG agreement**: there exists
   `final : MState` executing both the linked native x86 run and the register-IR
   run (`Step.Within w.flatten`) with exact `[store slot, load slot]` trace,
   `final.core.rip = continuation`, `final.core.read .rsp = pre.core.read .rsp`,
   confined 8-byte write `Memory.WritesOnly pre.memory final.memory slot 8`, and
   `witness.calleeCfg.evalPure 4 [.v64 (pre.core.read .rdi)] = some (some (.v32 ((final.core.read .rax).setWidth 32)))`.

Instantiated end-to-end on pinned `julianDayCallBagWire` + `julianDayStore` in
`Checks.julianDay_cut_end_to_end`.

### 2. Strict loader-to-execution leaf pair: `sqlite3_threadsafe` + `sqlite3Get4byte` (`ogLeafPair_dasl_exeLoaded_sound`)

Given canonical `bagWire : ByteArray`, `store : ByteStore`,
`checkOgLeafPairWire bagWire store = .ok witness` (**100% `.strict` IR**, zero
opaque bodies admitted), and `Dyn.ExeLoaded (Og.file :: fs) (0#64 :: bs) ifn false res m.memory`,
the theorem derives:

1. Exact SHA-256 content-addressed resolution and strict `scalar-expr/v1` IR
   agreement for both `sqlite3_threadsafe` and `sqlite3Get4byte`.
2. For `sqlite3_threadsafe` at `threadsafeDecl.extent.va` under `CallReady m exit`:
   `FirstReturn`, `Open9.Reaches`, silent `CLI.X86Linux` process execution
   preserving memory and descriptors, and
   `(final.core.read .rax).setWidth 32 = witness.threadsafePureLeaf.eval xs`
   for every input `xs`.
3. For `sqlite3Get4byte` under `BufferLeaf.Entry`:
   `BufferLeaf.Effect .get4 ... m exit` and
   `BufferLeaf.IR.Implements witness.get4BufferIr .get4`.

Instantiated end-to-end on pinned `ogLeafPairBagWire` + `ogLeafPairStore` in
`Checks.ogLeafPair_end_to_end`.

## Explicit assumptions, scope, and non-claims

- **Hash checks are exact-digest checks only:** `Sha256.integrityPolicy` checks
  deterministic FIPS 180-4 SHA-256 equality (`cid = objectCid bytes`); it does
  not axiomatize collision resistance.
- **No opaque behavioral admission:** `computeYMD` is opaque outside the
  relocated `+0x1d` PC32 call window justified by `Call.Bound raw`. Neither
  `computeYMD`'s full body, its remaining seven relocations, nor the unresolved
  `datetimeError` tail call are verified by this cut.
- **Environmental premises stay explicit:** `julianDay_dasl_cut_exec_sound`
  requires `Call.Bound raw` and `Call.Ready raw pre` (mapped code windows,
  16-byte-aligned disjoint readable/writable 8-byte stack slot).
  `ogLeafPair_dasl_exeLoaded_sound` requires zero-bias non-lazy `Dyn.ExeLoaded`
  and `CallReady` / `BufferLeaf.Entry`.
- **Untrusted claims:** `FunctionObj.claims` (`ClaimRef`) is never read by the
  seam; forging a `ClaimRef` string cannot bypass wrong bytes, wrong ABI,
  opaque bodies, wrong IR, or dropped open imports.
- **Not whole-SQLite verification:** these theorems cover the pinned SQLite
  3.54.1 leaves and the single `+0x1d` call cut; they make no claim about
  arbitrary SQL queries or unverified SQLite functions.

## Fail-closed negative checks (`Seam.Checks`)

| Test | Substitution | Observed fail-closed error |
| --- | --- | --- |
| `wrong_bytes_threadsafe_fails_closed` | `mov eax, 2; ret` with original `ClaimRef` and IR | `.wrongBodyBytes threadsafeId` |
| `wrong_bytes_validJulianDay_fails_closed` | 3-byte stub with original `ClaimRef` and CFG | `.wrongBodyBytes validJulianDayId` |
| `wrong_abi_validJulianDay_fails_closed` | `memoryEffect := .readWrite` on callee & manifest | `.wrongAbi validJulianDayId` |
| `opaque_smuggled_callee_fails_closed` | `.opaque` IR smuggled into behavioral callee with original `ClaimRef` | `.opaqueBodyNotAdmitted validJulianDayId` |
| `relocations_present_fails_closed` | `hasRelocations := true` on relocation-free leaf | `.relocationsPresent validJulianDayId` |
| `wrong_ir_threadsafe_fails_closed` | `constI32 2` IR with exact bytes and original `ClaimRef` | `.irMismatch threadsafeId` |
| `dropped_datetimeError_import_fails_closed` | Unresolved `datetimeError` removed from `imports` | `.missingOpenImport "computeYMD+0x12b:datetimeError"` |
| `closed_datetimeError_wire_rejected_by_openImport` | Extra wire closing site `0x12b` | `.openImportClosedAsWire "computeYMD+0x12b:datetimeError"` |
| `cross_bag_og_into_julianDay_fails_closed` / `cross_bag_julianDay_into_og_fails_closed` | Wrong bag fed into checker | `.missingMember ...` |
| `tampered_sha256_store_fails_closed` | Swapped bytes at `validJulianDayCid` in store | `.resolveFailed (.digestMismatch ...)` |

## Scaling roadmap (next 3 increments)

1. **Batch already-checked SQLite leaves through `checkStrictPairedMember`:**
   instantiate `MemberSpec` + `checkStrictPairedMember_sound` over the remaining
   leaves already proved in `Silmaril.Elf.LeafBundle.Dasl` (`sqlite3Put4byte`,
   `sqlite3_setlk_timeout` acyclic CFG, and the GCC 14 `ET_REL` leaves) so one
   checked `BagManifest` covers the entire leaf catalog with no new schema.
2. **Discharge a second call edge with a linked caller/callee cut:**
   pair `checkOpenImport` and `checkStrictPairedMember` with the existing
   `SqliteOneByteVarint` (`sqlite3BtreeParseCellNoPayload` → `sqlite3GetVarint32`)
   or `LinkWitness` + `Validation.lift` composition, keeping all unmodeled
   callees explicitly open in `manifest.imports`.
3. **Cross one effectful VDBE or pager/VFS boundary:**
   compose checked pure/buffer leaf bags underneath a stateful
   `MemoryEffect.readWrite` caller from `Silmaril.Machine.SqliteVfs.FileView`
   (`TableLeaf` / `VdbeLeaf`), binding explicit `MemEvent` footprint bounds at
   the bag boundary without claiming whole-database correctness.

## Reproduce checks

```sh
lake build --wfail \
  +Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Defs \
  +Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Thms \
  +Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Checks
```
