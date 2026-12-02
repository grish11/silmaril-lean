module

public import Silmaril.Elf.Corpus.SqliteDaslBag.Defs
public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Defs
public import Silmaril.Elf.Corpus.SqliteLeafSeam.Thms

/-! # Checked DASL-bag-to-execution seam for pinned SQLite artifacts

Reusable fail-closed checker connecting canonical DRISL function-bag wire bytes
and SHA-256 content-addressed stores (`Silmaril.Formats.Dasl.FunctionBag.Sha256`)
to the existing ELF/x86/IR/FunctionBag execution proofs:

- Always enforces `Sha256.integrityPolicy` (never silently uses `.decodeOnly`).
- Enforces `.strict` IR decoding and exact machine-code/ABI/IR agreement on
  every member claimed as behavioral evidence (`checkStrictPairedMember`).
- Explicitly classifies untranslated partial-cut callers as `.opaque`
  (`checkOpaqueCaller`) without ever admitting opaque bodies as behavioral
  evidence.
- Verifies that unresolved imports (e.g. `datetimeError`) remain explicitly
  open and are not dropped or closed as internal wires (`checkOpenImport`).
- Never trusts arbitrary `ClaimRef` strings as proofs.
-/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteDaslBag.Seam

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Formats.Dasl.FunctionBag.Sha256
open Silmaril.Elf.Corpus
open Silmaril.Elf.Corpus.SqliteDaslBag
open Silmaril.X86

/-- Fail-closed error diagnostics for the DASL-bag-to-execution seam. -/
inductive SeamError where
  | wireDecodeFailed
  | resolveFailed (err : ResolveError)
  | missingMember (id : LogicalId)
  | wrongAbi (id : LogicalId)
  | opaqueBodyNotAdmitted (id : LogicalId)
  | relocationsPresent (id : LogicalId)
  | wrongBodyBytes (id : LogicalId)
  | irDecodeFailed (id : LogicalId) (err : DialectError)
  | irMismatch (id : LogicalId)
  | expectedOpaqueCaller (id : LogicalId)
  | unexpectedWires
  | missingOpenImport (portName : String)
  | openImportClosedAsWire (portName : String)
  | missingExport (portName : String)
  | exportTargetMismatch (portName : String)
  deriving DecidableEq

/-- Reusable specification for a relocation-free paired (machine bytes + strict IR)
member bound to an independent Lean execution certificate. -/
structure MemberSpec where
  id : LogicalId
  expectedType : FuncType
  expectedBytes : ByteArray
  expectedIr : DecodedIr

/-- Witness that a manifest member resolved to a strict paired `FunctionObj`
agreeing on logical ID, ABI/type, machine bytes, and strict IR. -/
structure CheckedPairedMember (manifest : BagManifest) where
  entry : MemberEntry
  fn : FunctionObj
  env : IrEnvelope
  ir : DecodedIr

/-- Witness that an untranslated caller in a partial cut resolved with its
declared ABI and an explicit `silmaril/ir/opaque/v1` body (never admitted as
behavioral evidence). -/
structure CheckedOpaqueCaller (manifest : BagManifest) where
  entry : MemberEntry
  fn : FunctionObj
  opaqueBody : OpaqueBody

/-- Decode canonical DRISL `bagWire` and resolve every member against `store`
under mandatory FIPS 180-4 SHA-256 CID verification (`Sha256.integrityPolicy`). -/
def decodeAndResolveSha256 (irPolicy : DecodePolicy) (bagWire : ByteArray)
    (store : ByteStore) : Except SeamError ((m : BagManifest) × ResolvedBag m) :=
  match BagManifest.checkedWireDecode? bagWire with
  | none => .error .wireDecodeFailed
  | some checked =>
    match resolveBag integrityPolicy (some irPolicy) store checked.val with
    | .error err => .error (.resolveFailed err)
    | .ok rb => .ok ⟨checked.val, rb⟩

/-- Reusable fail-closed check for a behavioral leaf/callee member in a resolved
DASL bag. Ignores `ClaimRef` strings completely and checks actual resolved
`funcType`, relocation-free `.paired` x86 bytes, and `.strict` IR decoding. -/
def checkStrictPairedMember {manifest : BagManifest} (spec : MemberSpec)
    (rb : ResolvedBag manifest) : Except SeamError (CheckedPairedMember manifest) :=
  match manifest.findMember? spec.id, rb.lookup spec.id with
  | some entry, some fn =>
    if fn.funcType ≠ spec.expectedType then
      .error (.wrongAbi spec.id)
    else
      match fn.impl with
      | .paired .x86_64 bs hasRel env =>
        if hasRel then
          .error (.relocationsPresent spec.id)
        else if bs ≠ spec.expectedBytes then
          .error (.wrongBodyBytes spec.id)
        else
          match decodeIr .strict env with
          | .error err => .error (.irDecodeFailed spec.id err)
          | .ok ir =>
            if ir ≠ spec.expectedIr then
              .error (.irMismatch spec.id)
            else
              .ok ⟨entry, fn, env, ir⟩
      | _ => .error (.opaqueBodyNotAdmitted spec.id)
  | _, _ => .error (.missingMember spec.id)

/-- Reusable check for an explicitly opaque/untranslated caller in a partial cut.
Verifies logical ID, ABI/type, and explicit `silmaril/ir/opaque/v1` payload. -/
def checkOpaqueCaller {manifest : BagManifest} (id : LogicalId) (expectedType : FuncType)
    (rb : ResolvedBag manifest) : Except SeamError (CheckedOpaqueCaller manifest) :=
  match manifest.findMember? id, rb.lookup id with
  | some entry, some fn =>
    if fn.funcType ≠ expectedType then
      .error (.wrongAbi id)
    else
      match fn.impl with
      | .ir env =>
        match decodeIr .allowOpaque env with
        | .ok (.opaque ob) => .ok ⟨entry, fn, ob⟩
        | _ => .error (.expectedOpaqueCaller id)
      | _ => .error (.expectedOpaqueCaller id)
  | _, _ => .error (.missingMember id)

/-- Reusable check that an unresolved import remains explicitly open in
`manifest.imports` and has NOT been falsely closed as an internal wire at
`(caller, site)`. -/
def checkOpenImport (portName : String) (caller : LogicalId) (site : UInt64)
    (target : Option LogicalId) (symbol : String) (expectedType : FuncType)
    (kind : CallKind) (manifest : BagManifest) : Except SeamError BagImport :=
  match manifest.imports.find? (fun i =>
      i.portName == portName && i.caller == caller && i.site == site &&
      i.target == target && i.symbol == symbol && i.expectedType == expectedType &&
      i.kind == kind) with
  | none => .error (.missingOpenImport portName)
  | some imp =>
    if manifest.wires.any (fun w => w.caller == caller && w.site == site) then
      .error (.openImportClosedAsWire portName)
    else
      .ok imp

/-- Reusable check for a named ambient export (`fromSite = none`). -/
def checkAmbientExport (portName : String) (target : LogicalId) (symbol : String)
    (expectedType : FuncType) (manifest : BagManifest) : Except SeamError BagExport :=
  match manifest.exports.find? (·.portName == portName) with
  | none => .error (.missingExport portName)
  | some exp =>
    if exp.target == target && exp.fromSite == none && exp.symbol == symbol &&
       exp.exportedType == expectedType then
      .ok exp
    else
      .error (.exportTargetMismatch portName)

/-! ### 1. Pinned SQLite `computeYMD -> validJulianDay` linked-cut seam -/

def validJulianDaySpec : MemberSpec where
  id := validJulianDayId
  expectedType := validJulianDayObj.funcType
  expectedBytes := bytesOfX86 SqliteJulianDay.object.body
  expectedIr := .scalarCfg validJulianDayCfg

def expectedJulianDayWire : BagWire :=
  ⟨computeYMDId, 0x1d, validJulianDayId, .call⟩

/-- Checked witness for the pinned SQLite `computeYMD -> validJulianDay` cut. -/
structure JulianDayCutWitness where
  manifest : BagManifest
  resolved : ResolvedBag manifest
  callee : CheckedPairedMember manifest
  calleeCfg : ScalarCfg
  caller : CheckedOpaqueCaller manifest
  openDatetimeError : BagImport
  validJulianDayExport : BagExport

/-- Fail-closed cut check on a resolved DASL bag for `computeYMD -> validJulianDay`. -/
def checkJulianDayCutBag {manifest : BagManifest} (rb : ResolvedBag manifest) :
    Except SeamError JulianDayCutWitness :=
  match checkStrictPairedMember validJulianDaySpec rb with
  | .error err => .error err
  | .ok callee =>
    match checkOpaqueCaller computeYMDId computeYMDObj.funcType rb with
    | .error err => .error err
    | .ok caller =>
      if manifest.wires ≠ [expectedJulianDayWire] then
        .error .unexpectedWires
      else
        match checkOpenImport
            "computeYMD+0x12b:datetimeError" computeYMDId 0x12b (some datetimeErrorId)
            "datetimeError" sysvPtrToVoidReadWrite .tail manifest with
        | .error err => .error err
        | .ok openImp =>
          match checkAmbientExport
              "validJulianDay" validJulianDayId "validJulianDay" validJulianDayObj.funcType manifest with
          | .error err => .error err
          | .ok exp =>
            match callee.ir with
            | .scalarCfg cfg => .ok ⟨manifest, rb, callee, cfg, caller, openImp, exp⟩
            | _ => .error (.irMismatch validJulianDayId)

/-- End-to-end checked wire entry point for `computeYMD -> validJulianDay`.
Uses mandatory `Sha256.integrityPolicy` (never `.decodeOnly`); allows opaque IR
on the untranslated caller `computeYMD` while enforcing `.strict` on the
behavioral callee `validJulianDay`. -/
def checkJulianDayCutWire (bagWire : ByteArray) (store : ByteStore) :
    Except SeamError JulianDayCutWitness :=
  match decodeAndResolveSha256 .allowOpaque bagWire store with
  | .error err => .error err
  | .ok ⟨_, rb⟩ => checkJulianDayCutBag rb

/-! ### 2. Pinned SQLite `-Og` `sqlite3_threadsafe` + `sqlite3Get4byte` strict loader seam -/

def threadsafeSpec : MemberSpec where
  id := threadsafeId
  expectedType := threadsafeObj.funcType
  expectedBytes := bytesOfX86 SqliteAssembly.returnOne.bytes
  expectedIr := .scalarExpr threadsafeExpr

def get4Spec : MemberSpec where
  id := get4Id
  expectedType := get4Obj.funcType
  expectedBytes := bytesOfX86 SqliteBufferLeaves.Og.get4.code
  expectedIr := .scalarExpr get4Expr

/-- Checked witness for the strict-resolved pinned SQLite `-Og` leaf pair. -/
structure OgLeafPairWitness where
  manifest : BagManifest
  resolved : ResolvedBag manifest
  threadsafe : CheckedPairedMember manifest
  threadsafePureLeaf : PureLeaf.Canonical.Expr
  get4 : CheckedPairedMember manifest
  get4BufferIr : BufferLeaf.IR.Body
  threadsafeExport : BagExport
  get4Export : BagExport

/-- Fail-closed check on a strict-resolved DASL bag for the pinned `-Og` leaf pair. -/
def checkOgLeafPairBag {manifest : BagManifest} (rb : ResolvedBag manifest) :
    Except SeamError OgLeafPairWitness :=
  match checkStrictPairedMember threadsafeSpec rb with
  | .error err => .error err
  | .ok ts =>
    match checkStrictPairedMember get4Spec rb with
    | .error err => .error err
    | .ok g4 =>
      if !manifest.wires.isEmpty then
        .error .unexpectedWires
      else
        match checkAmbientExport
            "sqlite3_threadsafe" threadsafeId "sqlite3_threadsafe" threadsafeObj.funcType manifest with
        | .error err => .error err
        | .ok tsExp =>
          match checkAmbientExport
              "sqlite3Get4byte" get4Id "sqlite3Get4byte" get4Obj.funcType manifest with
          | .error err => .error err
          | .ok g4Exp =>
            match ts.ir, g4.ir with
            | .scalarExpr tsExpr, .scalarExpr g4Expr =>
              match scalarExprToPureLeaf? tsExpr, scalarExprToBufferIR? g4Expr with
              | some pureLeaf, some bufIr =>
                .ok ⟨manifest, rb, ts, pureLeaf, g4, bufIr, tsExp, g4Exp⟩
              | none, _ => .error (.irMismatch threadsafeId)
              | _, none => .error (.irMismatch get4Id)
            | .scalarExpr _, _ => .error (.irMismatch get4Id)
            | _, _ => .error (.irMismatch threadsafeId)

/-- End-to-end strict checked wire entry point for the pinned `-Og` leaf pair.
Enforces BOTH mandatory `Sha256.integrityPolicy` AND `.strict` IR policy
(zero opaque bodies admitted anywhere in the bag). -/
def checkOgLeafPairWire (bagWire : ByteArray) (store : ByteStore) :
    Except SeamError OgLeafPairWitness :=
  match decodeAndResolveSha256 .strict bagWire store with
  | .error err => .error err
  | .ok ⟨_, rb⟩ => checkOgLeafPairBag rb

end Silmaril.Elf.Corpus.SqliteDaslBag.Seam
