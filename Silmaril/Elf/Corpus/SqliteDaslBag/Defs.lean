module

public import Silmaril.Formats.Dasl.FunctionBag.Sha256.Defs
public import Silmaril.Elf.Corpus.SqliteAssembly.Checks
public import Silmaril.Elf.Corpus.SqliteBufferLeaves.Defs
public import Silmaril.Elf.Corpus.SqliteTranslationRecord.Defs
public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Defs
public import Silmaril.X86.PureLeaf.Canonical.Defs
public import Silmaril.X86.BufferLeaf.IR.Defs

/-! # Real SQLite 3.54.1 fixtures for DASL assembly types, basic IR, and content-linked function bags

Connects the pure DASL schemas (`AsmFuncType`, `BasicIr`, `FunctionBag`,
`FunctionBag.Sha256`) to actual pinned SQLite 3.54.1 artifacts already
verified in this repository:

1. `ogLeafPairBag`: pinned GCC `-Og` `libsqlite3.so` leaves
   `sqlite3_threadsafe` (matching `SqliteAssembly.returnOne` and
   `SqliteTranslationRecord.threadsafeDecl`) and `sqlite3Get4byte`
   (matching `SqliteBufferLeaves.Og.get4` and `SqliteTranslationRecord.getDecl`),
   paired with `silmaril/ir/scalar-expr/v1` bodies and linked by real FIPS 180-4
   SHA-256 DASL CIDs.
2. `julianDayCallBag`: pinned ET_REL caller/callee cut (`computeYMD` calling
   `validJulianDay` at `+0x1d` with open import `datetimeError` at `+0x12b`)
   from `SqliteJulianDay.Bag.Call`, where `validJulianDay` carries a 3-block
   acyclic `silmaril/ir/scalar-cfg/v1` SSA body and `computeYMD` carries an
   explicit `silmaril/ir/opaque/v1` body (honestly reflecting that only the
   call window is translated).

Semantic proof bridges project the decoded DASL IR bodies into
`X86.PureLeaf.Canonical.Expr`, `X86.BufferLeaf.IR.Body`, and
`SqliteJulianDay.result` — keeping format resolution strictly separate from
execution semantics.
-/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteDaslBag

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Formats.Dasl.FunctionBag.Sha256
open Silmaril.Elf.Corpus
open Silmaril.X86

/-- Canonical DRISL wire bytes emitted by `Wire.canonicalModel`. -/
def canonicalBytes (tree : Shallow Wire.Cid) : ByteArray :=
  (Wire.canonicalModel tree).encode.toByteArray

def bytesOfX86 (bs : List Byte) : ByteArray :=
  ⟨(bs.map fun b => b.toNat.toUInt8).toArray⟩

/-! ### 1. Pinned SQLite 3.54.1 `-Og` leaf pair (`sqlite3_threadsafe` + `sqlite3Get4byte`) -/

def threadsafeId : LogicalId := ⟨0, 2854⟩
def get4Id : LogicalId := ⟨0, 1294⟩

def threadsafeExpr : ScalarExpr := .constI32 1
def threadsafeIrEnv : IrEnvelope :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ [pureNoMemExt] threadsafeExpr

def threadsafeProvenance : SymbolProvenance where
  artifactSha256 := SqliteTranslationRecord.provenance.artifactSha256
  rawSymbol := SqliteTranslationRecord.threadsafeDecl.id
  sectionIndex := SqliteTranslationRecord.threadsafeDecl.extent.symbolTable
  address := SqliteTranslationRecord.threadsafeDecl.extent.va
  fileOffset := SqliteTranslationRecord.threadsafeDecl.extent.fileOffset
  size := SqliteTranslationRecord.threadsafeDecl.extent.size
  fileKind := "shared"

def threadsafeObj : FunctionObj where
  id := threadsafeId
  funcType := sysvVoidToI32Pure [⟨"sqlite-profile", "gcc-Og-leaf"⟩]
  provenance := some threadsafeProvenance
  impl := .paired .x86_64 (bytesOfX86 SqliteAssembly.returnOne.bytes) false threadsafeIrEnv
  claims :=
    [⟨"lean-theorem/v1", "Silmaril.Elf.Corpus.SqliteLeafSeam.og_threadsafe_of_exeLoaded",
      none, "FirstReturn + Open9 + CLI.X86Linux from Dyn.ExeLoaded"⟩]
  annotations := []

def get4Expr : ScalarExpr := .bswap32 (.loadLE32 (.param 0))
def get4IrEnv : IrEnvelope :=
  scalarExprDialect.encodeEnvelope ⟨[.ptr], [.i32]⟩ [] get4Expr

def get4Provenance : SymbolProvenance where
  artifactSha256 := SqliteTranslationRecord.provenance.artifactSha256
  rawSymbol := SqliteTranslationRecord.getDecl.id
  sectionIndex := SqliteTranslationRecord.getDecl.extent.symbolTable
  address := SqliteTranslationRecord.getDecl.extent.va
  fileOffset := SqliteTranslationRecord.getDecl.extent.fileOffset
  size := SqliteTranslationRecord.getDecl.extent.size
  fileKind := "shared"

def get4Obj : FunctionObj where
  id := get4Id
  funcType := sysvPtrToI32ReadOnly [⟨"sqlite-profile", "gcc-Og-buffer-leaf"⟩]
  provenance := some get4Provenance
  impl := .paired .x86_64 (bytesOfX86 SqliteBufferLeaves.Og.get4.code) false get4IrEnv
  claims :=
    [⟨"lean-theorem/v1", "Silmaril.Elf.Corpus.SqliteLeafSeam.og_get4_of_exeLoaded",
      none, "BufferLeaf.Effect .get4 from Dyn.ExeLoaded"⟩]
  annotations := []

def threadsafeWire : ByteArray := canonicalBytes threadsafeObj.toDasl
def get4Wire : ByteArray := canonicalBytes get4Obj.toDasl

def threadsafeCid : Wire.Cid := objectCid threadsafeWire
def get4Cid : Wire.Cid := objectCid get4Wire

def ogLeafPairStore : ByteStore :=
  storeOfList [(get4Cid, get4Wire), (threadsafeCid, threadsafeWire)]

/-- Content-addressed DASL function bag for the pinned SQLite 3.54.1 `-Og`
leaf pair (`sqlite3Get4byte` and `sqlite3_threadsafe`). Note canonical member
ordering by `LogicalId`: `(0, 1294) < (0, 2854)`. -/
def ogLeafPairBag : BagManifest where
  bagName := "sqlite-3541-og-leaf-pair"
  provenance := some SqliteTranslationRecord.provenance
  members :=
    [⟨get4Id, get4Obj.funcType, get4Cid⟩,
     ⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩]
  wires := []
  imports := []
  exports :=
    [⟨"sqlite3Get4byte", get4Id, none, "sqlite3Get4byte", get4Obj.funcType⟩,
     ⟨"sqlite3_threadsafe", threadsafeId, none, "sqlite3_threadsafe", threadsafeObj.funcType⟩]
  residual := []
  annotations := [⟨"source-artifact", "libsqlite3.so (SQLite 3.54.1 GCC -Og)"⟩]

def ogLeafPairBagWire : ByteArray := canonicalBytes ogLeafPairBag.toDasl
def ogLeafPairBagCid : Wire.Cid := objectCid ogLeafPairBagWire

/-! ### 2. Pinned SQLite 3.54.1 caller/callee bag (`computeYMD` -> `validJulianDay`) -/

def validJulianDayId : LogicalId := ⟨0, 25⟩
def computeYMDId : LogicalId := ⟨1, 1079⟩
def datetimeErrorId : LogicalId := ⟨2, 1077⟩

/-- 3-block acyclic SSA CFG for `validJulianDay`:
returns `1 : i32` iff `0 ≤_u arg ≤_u 0x1a6401072fdff` (`DateTime.maxIJD`), else `0`. -/
def validJulianDayCfg : ScalarCfg where
  blocks :=
    [⟨0, [⟨0, .i64⟩],
       [⟨1, .i64, .constI64 0x1a6401072fdff⟩,
        ⟨2, .bool, .ule .w64 0 1⟩],
       .condBr 2 1 [] 2 []⟩,
     ⟨1, [], [⟨3, .i32, .constI32 1⟩], .ret (some 3)⟩,
     ⟨2, [], [⟨4, .i32, .constI32 0⟩], .ret (some 4)⟩]

def validJulianDayIrEnv : IrEnvelope :=
  scalarCfgDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ [acyclicExt] validJulianDayCfg

def validJulianDayObj : FunctionObj where
  id := validJulianDayId
  funcType := sysvI64ToI32Pure [⟨"sqlite-profile", "et-rel-retention-leaf"⟩]
  provenance := none
  impl := .paired .x86_64 (bytesOfX86 SqliteJulianDay.object.body) false validJulianDayIrEnv
  claims :=
    [⟨"lean-theorem/v1", "Silmaril.Elf.Corpus.SqliteJulianDay.first_return",
      none, "FirstReturn matching DateTime.validIJD"⟩]
  annotations := []

def computeYMDOpaque : OpaqueBody :=
  ⟨"only the call window at +0x1d is translated in SqliteJulianDay.Bag.Call", "x86-64/et-rel"⟩

def computeYMDIrEnv : IrEnvelope :=
  opaqueDialect.encodeEnvelope ⟨[.ptr], []⟩ [] computeYMDOpaque

def computeYMDObj : FunctionObj where
  id := computeYMDId
  funcType := sysvPtrToVoidReadWrite 64 [⟨"sqlite-profile", "et-rel-call-window"⟩]
  provenance := none
  impl := .ir computeYMDIrEnv
  claims :=
    [⟨"lean-theorem/v1", "Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.link",
      none, "witnessed PC32 call handoff at +0x1d to validJulianDay"⟩]
  annotations := []

def validJulianDayWire : ByteArray := canonicalBytes validJulianDayObj.toDasl
def computeYMDWire : ByteArray := canonicalBytes computeYMDObj.toDasl

def validJulianDayCid : Wire.Cid := objectCid validJulianDayWire
def computeYMDCid : Wire.Cid := objectCid computeYMDWire

def julianDayStore : ByteStore :=
  storeOfList [(validJulianDayCid, validJulianDayWire), (computeYMDCid, computeYMDWire)]

/-- Flattened caller/callee bag mirroring `SqliteJulianDay.Bag.Call.link.flatten`:
internal call wire `(computeYMD, 0x1d) -> validJulianDay`, open import
`datetimeError` at `(computeYMD, 0x12b)`, and ambient export `validJulianDay`. -/
def julianDayCallBag : BagManifest where
  bagName := "sqlite-3541-julian-day-call-bag"
  provenance := none
  members :=
    [⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
     ⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩]
  wires :=
    [⟨computeYMDId, 0x1d, validJulianDayId, .call⟩]
  imports :=
    [⟨"computeYMD+0x12b:datetimeError", computeYMDId, 0x12b, some datetimeErrorId,
      "datetimeError", sysvPtrToVoidReadWrite, .tail⟩]
  exports :=
    [⟨"validJulianDay", validJulianDayId, none, "validJulianDay", validJulianDayObj.funcType⟩]
  residual :=
    [⟨1, "computeYMD-untranslated-body", none,
      "bytes outside the +0x1d PC32 call window remain untranslated residual"⟩]
  annotations := []

def julianDayCallBagWire : ByteArray := canonicalBytes julianDayCallBag.toDasl
def julianDayCallBagCid : Wire.Cid := objectCid julianDayCallBagWire

/-! ### 3. Semantic IR projection bridges (separate from DASL format codecs) -/

def argOfIndex? : UInt64 → Option PureLeaf.Canonical.Arg
  | 0 => some .first
  | 1 => some .second
  | 2 => some .third
  | 3 => some .fourth
  | 4 => some .fifth
  | 5 => some .sixth
  | _ => none

/-- Project the pure 32-bit subset of `BasicIr.ScalarExpr` into
`X86.PureLeaf.Canonical.Expr`. -/
def scalarExprToPureLeaf? : ScalarExpr → Option PureLeaf.Canonical.Expr
  | .param idx => (argOfIndex? idx).map .arg
  | .constI32 val => some (.literal val.toBitVec)
  | .add .w32 a (.constI32 off) => (scalarExprToPureLeaf? a).map (·.addImm off.toBitVec)
  | .and .w32 a (.constI32 mask) => (scalarExprToPureLeaf? a).map (·.andImm mask.toBitVec)
  | .select (.slt .w32 lhs (.constI32 rhs)) yes no => do
    return .ifSlt (← scalarExprToPureLeaf? lhs) rhs.toBitVec
      (← scalarExprToPureLeaf? yes) (← scalarExprToPureLeaf? no)
  | _ => none

/-- Project the 4-byte buffer-read subset of `BasicIr.ScalarExpr` into
`X86.BufferLeaf.IR.Body`. -/
def scalarExprToBufferIR? : ScalarExpr → Option BufferLeaf.IR.Body
  | .bswap32 (.loadLE32 (.param 0)) => some (.result (.bswap .loadLE))
  | _ => none

end Silmaril.Elf.Corpus.SqliteDaslBag
