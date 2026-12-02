module

public import Silmaril.Formats.Dasl.BasicIr.Defs
public import Silmaril.Formats.Dasl.CallGraph.Defs
public import Silmaril.Formats.Dasl.Resolve.Defs
public import Silmaril.Semantics.FunctionBag.Defs

/-! # DASL per-function objects and content-linked function bags

Defines two versioned DASL schemas over canonical DRISL wire bytes and canonical
DASL CID links (`Wire.Cid`):

1. `silmaril/asm-function/v1` (`FunctionObj`): a complete per-function object
   separating stable logical identity (`LogicalId`), checked ABI/type interface
   (`AsmFuncType.FuncType`), optional raw symbol/ELF provenance
   (`SymbolProvenance`), exact implementation/body (`ImplBody`, including
   machine bytes, extensible `BasicIr.IrEnvelope`, paired bytes+IR, or explicit
   opaque), untrusted claim/proof references (`ClaimRef`), and optional
   annotations.
2. `silmaril/function-bag/v1` (`BagManifest`): a function bag manifest
   separating stable logical member IDs, declared member ABI/types, canonical
   DRISL Tag-42 object CID links (`Link.obj`) to complete per-function DASL
   objects, internal call graph wires by logical ID (so recursive call sets do
   not create cycles in hashed object CIDs), open imports, named exports, and
   explicit residual references.

Graph/schema validity (`BagManifest.WF`), store/CID-byte resolution
(`resolveBag`, parameterized by an explicit `IntegrityPolicy`), and execution
semantics (supplied only by separate proof bridges) are kept strictly distinct.
SHA-256 CID instantiation lives in `Silmaril.Formats.Dasl.FunctionBag.Sha256`
so core schemas and proofs stay free of cryptographic dependencies.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.FunctionBag

open Silmaril.Formats
open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr

/-! ### Canonical DASL CID constructors from 32-byte digests -/

/-- Binary CIDv1 bytes for a DRISL object (`codec = 0x71`, SHA-256 `0x12`, 32 bytes). -/
def objectCidBytesOfDigest (digest : List UInt8) : List UInt8 :=
  [0x01, 0x71, 0x12, 0x20] ++ digest

/-- Binary CIDv1 bytes for a raw blob (`codec = 0x55`, SHA-256 `0x12`, 32 bytes). -/
def rawCidBytesOfDigest (digest : List UInt8) : List UInt8 :=
  [0x01, 0x55, 0x12, 0x20] ++ digest

theorem objectCidBytesOfDigest_accepted {digest : List UInt8} (hlen : digest.length = 32) :
    Cbor.Drisl.CidProfile.dasl.accepts (objectCidBytesOfDigest digest) = true := by
  simp [Cbor.Drisl.CidProfile.accepts, Cbor.Drisl.cidOk, Cbor.Drisl.LinkRule.dasl,
    objectCidBytesOfDigest, hlen]

theorem rawCidBytesOfDigest_accepted {digest : List UInt8} (hlen : digest.length = 32) :
    Cbor.Drisl.CidProfile.dasl.accepts (rawCidBytesOfDigest digest) = true := by
  simp [Cbor.Drisl.CidProfile.accepts, Cbor.Drisl.cidOk, Cbor.Drisl.LinkRule.dasl,
    rawCidBytesOfDigest, hlen]

/-- Construct a canonical DASL object CID (`codec = 0x71`) from any 32-byte digest. -/
def mkObjectCid (digest : List UInt8) (hlen : digest.length = 32) : Wire.Cid :=
  ⟨objectCidBytesOfDigest digest, objectCidBytesOfDigest_accepted hlen⟩

/-- Construct a canonical DASL raw-blob CID (`codec = 0x55`) from any 32-byte digest. -/
def mkRawCid (digest : List UInt8) (hlen : digest.length = 32) : Wire.Cid :=
  ⟨rawCidBytesOfDigest digest, rawCidBytesOfDigest_accepted hlen⟩

/-! ### Logical function identity -/

/-- Manifest-scoped logical function identity `(owner, slot)` with exact 64-bit
wire representation, projecting injectively to `Semantics.FunctionBag.FunctionId`. -/
structure LogicalId where
  owner : UInt64
  slot : UInt64
  deriving DecidableEq, Repr

def LogicalId.toFunctionId (id : LogicalId) : Silmaril.Semantics.FunctionBag.FunctionId :=
  ⟨id.owner.toNat, id.slot.toNat⟩

def logicalIdLT (a b : LogicalId) : Prop :=
  a.owner < b.owner ∨ (a.owner = b.owner ∧ a.slot < b.slot)

instance : DecidableRel logicalIdLT :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∧ _))

/-! ### Per-function DASL object (`silmaril/asm-function/v1`) -/

def functionVersion : String := "silmaril/asm-function/v1"

/-- Raw symbol and binary extent provenance. Explicitly distinct from both
`LogicalId` (manifest identity) and `Wire.Cid` (content-addressed reference). -/
structure SymbolProvenance where
  artifactSha256 : String
  rawSymbol : String
  sectionIndex : UInt64
  address : UInt64
  fileOffset : UInt64
  size : UInt64
  fileKind : String
  deriving DecidableEq, Repr

def validHexSha256 (s : String) : Prop :=
  s.length = 64 ∧ s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) = true

instance (s : String) : Decidable (validHexSha256 s) :=
  inferInstanceAs (Decidable (_ ∧ _))

def SymbolProvenance.WF (p : SymbolProvenance) : Prop :=
  validHexSha256 p.artifactSha256 ∧
  p.rawSymbol ≠ "" ∧
  0 < p.size.toNat ∧
  (p.fileKind = "executable" ∨ p.fileKind = "shared" ∨ p.fileKind = "relocatable") ∧
  p.address.toNat + p.size.toNat ≤ 2 ^ 64 ∧
  p.fileOffset.toNat + p.size.toNat ≤ 2 ^ 64

instance (p : SymbolProvenance) : Decidable p.WF :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

inductive Arch where
  | x86_64
  deriving DecidableEq, Repr

/-- Exact function implementation/body, keeping raw machine code, lifted IR,
paired machine+IR, and explicit opaque/untranslated bodies distinct. -/
inductive ImplBody where
  | machineBytes (arch : Arch) (bytes : ByteArray) (hasRelocations : Bool)
  | ir (envelope : IrEnvelope)
  | paired (arch : Arch) (bytes : ByteArray) (hasRelocations : Bool) (envelope : IrEnvelope)
  | opaque (reason : String)

def ImplBody.envelope? : ImplBody → Option IrEnvelope
  | .ir env | .paired _ _ _ env => some env
  | .machineBytes .. | .opaque _ => none

def ImplBody.bytes? : ImplBody → Option ByteArray
  | .machineBytes _ bs _ | .paired _ bs _ _ => some bs
  | .ir _ | .opaque _ => none

def ImplBody.WF (sig : TypeSig) : ImplBody → Prop
  | .machineBytes _ bs _ => 0 < bs.size
  | .ir env => env.WF ∧ env.sig = sig
  | .paired _ bs _ env => 0 < bs.size ∧ env.WF ∧ env.sig = sig
  | .opaque reason => reason ≠ ""

instance (sig : TypeSig) (impl : ImplBody) : Decidable (impl.WF sig) := by
  cases impl <;> unfold ImplBody.WF <;> infer_instance

/-- Explicitly untrusted external claim or proof/translation-record reference.
Format decoding and bag resolution never verify the claim itself. -/
structure ClaimRef where
  claimKind : String
  ref : String
  targetLink : Option (Link Wire.Cid)
  note : String
  deriving DecidableEq

def ClaimRef.WF (c : ClaimRef) : Prop :=
  c.claimKind ≠ "" ∧ c.ref ≠ "" ∧
    match c.targetLink with
    | none => True
    | some link => Wire.ValidLink link

instance (c : ClaimRef) : Decidable c.WF := by
  unfold ClaimRef.WF
  cases h : c.targetLink with
  | none => infer_instance
  | some link =>
    cases link <;> unfold Wire.ValidLink Wire.IsObjectCid Wire.IsRawCid <;> infer_instance

/-- Complete per-function DASL object (`silmaril/asm-function/v1`). -/
structure FunctionObj where
  id : LogicalId
  funcType : FuncType
  provenance : Option SymbolProvenance
  impl : ImplBody
  claims : List ClaimRef
  annotations : List Annotation

def FunctionObj.WF (fn : FunctionObj) : Prop :=
  fn.funcType.WF ∧
  (match fn.provenance with
   | none => True
   | some p =>
     p.WF ∧
     match fn.impl.bytes? with
     | none => True
     | some bs => bs.size = p.size.toNat) ∧
  fn.impl.WF fn.funcType.typeSig ∧
  (∀ c ∈ fn.claims, c.WF) ∧
  AnnotationsWF fn.annotations

instance (cid : Wire.Cid) : Decidable (Wire.IsObjectCid cid) := by
  unfold Wire.IsObjectCid; infer_instance

instance (cid : Wire.Cid) : Decidable (Wire.IsRawCid cid) := by
  unfold Wire.IsRawCid; infer_instance

instance (fn : FunctionObj) : Decidable fn.WF := by
  unfold FunctionObj.WF
  cases fn.provenance with
  | none => infer_instance
  | some _ => cases fn.impl.bytes? <;> infer_instance

def FunctionObj.check (fn : FunctionObj) : Bool := decide fn.WF

abbrev CheckedFunctionObj := { fn : FunctionObj // fn.WF }

def FunctionObj.checked? (fn : FunctionObj) : Option CheckedFunctionObj :=
  if h : fn.WF then some ⟨fn, h⟩ else none

/-! ### Function bag manifest (`silmaril/function-bag/v1`) -/

def bagVersion : String := "silmaril/function-bag/v1"

inductive CallKind where
  | call | tail | indirect
  deriving DecidableEq, Repr

/-- One member in a function bag manifest: stable logical ID, declared ABI/type
interface, and canonical content-addressed object CID link to its `FunctionObj`. -/
structure MemberEntry where
  id : LogicalId
  declaredType : FuncType
  target : Wire.Cid
  deriving DecidableEq

/-- Internal call-graph edge identified purely by logical `LogicalId`s and site,
so mutually recursive functions do not induce cycles in hashed object CIDs. -/
structure BagWire where
  caller : LogicalId
  site : UInt64
  target : LogicalId
  kind : CallKind
  deriving DecidableEq, Repr

def BagWire.key (w : BagWire) : LogicalId × UInt64 × LogicalId :=
  (w.caller, w.site, w.target)

def wireKeyLT (a b : LogicalId × UInt64 × LogicalId) : Prop :=
  logicalIdLT a.1 b.1 ∨
    (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ logicalIdLT a.2.2 b.2.2)))

instance : DecidableRel wireKeyLT :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∧ (_ ∨ _ ∧ _)))

structure BagImport where
  portName : String
  caller : LogicalId
  site : UInt64
  target : Option LogicalId
  symbol : String
  expectedType : FuncType
  kind : CallKind
  deriving DecidableEq, Repr

structure BagExport where
  portName : String
  target : LogicalId
  fromSite : Option (LogicalId × UInt64)
  symbol : String
  exportedType : FuncType
  deriving DecidableEq, Repr

structure ResidualRef where
  owner : UInt64
  label : String
  blobLink : Option Wire.Cid
  reason : String
  deriving DecidableEq

/-- Function bag manifest (`silmaril/function-bag/v1`). -/
structure BagManifest where
  bagName : String
  provenance : Option CallGraph.Provenance
  members : List MemberEntry
  wires : List BagWire
  imports : List BagImport
  exports : List BagExport
  residual : List ResidualRef
  annotations : List Annotation
  deriving DecidableEq

def BagManifest.memberIds (m : BagManifest) : List LogicalId :=
  m.members.map MemberEntry.id

def BagManifest.findMember? (m : BagManifest) (id : LogicalId) : Option MemberEntry :=
  m.members.find? (·.id == id)

def BagManifest.WF (m : BagManifest) : Prop :=
  m.bagName ≠ "" ∧
  (match m.provenance with
   | none => True
   | some p => p.validDigest) ∧
  m.memberIds.IsChain logicalIdLT ∧
  (∀ entry ∈ m.members, entry.declaredType.WF ∧ Wire.IsObjectCid entry.target) ∧
  (m.wires.map BagWire.key).IsChain wireKeyLT ∧
  (∀ w ∈ m.wires, w.caller ∈ m.memberIds ∧ w.target ∈ m.memberIds) ∧
  (m.imports.map BagImport.portName).IsChain (· < ·) ∧
  (∀ i ∈ m.imports, i.portName ≠ "" ∧ i.caller ∈ m.memberIds ∧ i.expectedType.WF) ∧
  (m.exports.map BagExport.portName).IsChain (· < ·) ∧
  (∀ e ∈ m.exports,
    e.portName ≠ "" ∧ e.target ∈ m.memberIds ∧ e.exportedType.WF ∧
    ∃ entry ∈ m.members, entry.id = e.target ∧ entry.declaredType = e.exportedType) ∧
  (∀ r ∈ m.residual, r.label ≠ "" ∧
    match r.blobLink with
    | none => True
    | some cid => Wire.IsRawCid cid) ∧
  AnnotationsWF m.annotations

instance (m : BagManifest) : Decidable m.WF := by
  unfold BagManifest.WF
  haveI : ∀ r : ResidualRef, Decidable (r.label ≠ "" ∧ match r.blobLink with | none => True | some cid => Wire.IsRawCid cid) :=
    fun r => by cases r.blobLink <;> infer_instance
  cases m.provenance <;> infer_instance

def BagManifest.check (m : BagManifest) : Bool := decide m.WF

abbrev CheckedBagManifest := { m : BagManifest // m.WF }

def BagManifest.checked? (m : BagManifest) : Option CheckedBagManifest :=
  if h : m.WF then some ⟨m, h⟩ else none

/-! ### Projection to `Silmaril.Semantics.FunctionBag.Shape` -/

/-- Project a DASL `BagManifest` into the repository's semantic
`Semantics.FunctionBag.Shape`, preserving logical IDs, wires, typed imports,
and typed exports. -/
def BagManifest.toShape (m : BagManifest) :
    Silmaril.Semantics.FunctionBag.Shape FuncType MemoryEffect where
  members := m.members.map fun entry => entry.id.toFunctionId
  wires := m.wires.map fun w => ⟨w.caller.toFunctionId, w.site.toNat, w.target.toFunctionId⟩
  imports := m.imports.map fun i =>
    ⟨⟨i.portName, (i.caller.toFunctionId, i.site.toNat), i.target.map LogicalId.toFunctionId⟩,
      i.symbol, i.expectedType, [i.expectedType.abi.memoryEffect]⟩
  exports := m.exports.map fun e =>
    ⟨⟨e.portName, e.target.toFunctionId,
        e.fromSite.map fun p => (p.1.toFunctionId, p.2.toNat)⟩,
      e.symbol, e.exportedType, [e.exportedType.abi.memoryEffect]⟩
  effects := [.none, .readOnly, .readWrite]

/-! ### Canonical DASL codecs -/

namespace Shape

def optCodec {α : Type} (c : Encode.TotalCodec α (Shallow Wire.Cid)) :
    Encode.TotalCodec (Option α) (Shallow Wire.Cid) where
  encode
    | none => .null
    | some a => Encode.list.encode [.string "some", c.encode a]
  decode?
    | .null => some none
    | tree => do
      match ← Encode.list.decode? tree with
      | [.string "some", payload] => (c.decode? payload).map some
      | _ => none
  recovers o := by cases o <;> simp [Encode.list, c.recovers]

def logicalId : Encode.TotalCodec LogicalId (Shallow Wire.Cid) where
  encode id := Encode.list.encode [.i64 id.owner, .i64 id.slot]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.i64 o, .i64 s] => some ⟨o, s⟩
    | _ => none
  recovers _ := rfl

def symbolProvenance : Encode.TotalCodec SymbolProvenance (Shallow Wire.Cid) where
  encode p := Encode.list.encode
    [.string p.artifactSha256, .string p.rawSymbol, .i64 p.sectionIndex,
      .i64 p.address, .i64 p.fileOffset, .i64 p.size, .string p.fileKind]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string sha, .string sym, .i64 sec, .i64 addr, .i64 off, .i64 sz, .string kind] =>
      some ⟨sha, sym, sec, addr, off, sz, kind⟩
    | _ => none
  recovers _ := rfl

def arch : Encode.TotalCodec Arch (Shallow Wire.Cid) where
  encode
    | .x86_64 => .string "x86_64"
  decode?
    | .string "x86_64" => some .x86_64
    | _ => none
  recovers a := by cases a; rfl

def implBody : Encode.TotalCodec ImplBody (Shallow Wire.Cid) where
  encode
    | .machineBytes a bs rel =>
      Encode.list.encode [.string "machine-bytes", arch.encode a, .bytes bs, .bool rel]
    | .ir env =>
      Encode.list.encode [.string "ir", BasicIr.Shape.envelope.encode env]
    | .paired a bs rel env =>
      Encode.list.encode
        [.string "paired", arch.encode a, .bytes bs, .bool rel, BasicIr.Shape.envelope.encode env]
    | .opaque reason =>
      Encode.list.encode [.string "opaque", .string reason]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string "machine-bytes", aTree, .bytes bs, .bool rel] =>
      return .machineBytes (← arch.decode? aTree) bs rel
    | [.string "ir", envTree] =>
      return .ir (← BasicIr.Shape.envelope.decode? envTree)
    | [.string "paired", aTree, .bytes bs, .bool rel, envTree] =>
      return .paired (← arch.decode? aTree) bs rel (← BasicIr.Shape.envelope.decode? envTree)
    | [.string "opaque", .string reason] =>
      some (.opaque reason)
    | _ => none
  recovers impl := by cases impl <;> simp [Encode.TotalCodec.recovers]

def claimRef : Encode.TotalCodec ClaimRef (Shallow Wire.Cid) where
  encode c := Encode.list.encode
    [.string c.claimKind, .string c.ref, (optCodec Encode.link).encode c.targetLink, .string c.note]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string k, .string r, linkTree, .string note] =>
      return ⟨k, r, ← (optCodec Encode.link).decode? linkTree, note⟩
    | _ => none
  recovers c := by cases c; simp [Encode.TotalCodec.recovers]

def functionObj : Encode.TotalCodec FunctionObj (Shallow Wire.Cid) where
  encode fn := Encode.list.encode
    [.string functionVersion,
      Encode.list.encode
        [logicalId.encode fn.id,
          AsmFuncType.Shape.body.encode fn.funcType,
          (optCodec symbolProvenance).encode fn.provenance,
          implBody.encode fn.impl,
          (Encode.listOf claimRef).encode fn.claims,
          (Encode.listOf AsmFuncType.Shape.annotation).encode fn.annotations]]
  decode? tree := do
    let [.string tag, body] ← Encode.list.decode? tree | none
    if tag ≠ functionVersion then none else
      match ← Encode.list.decode? body with
      | [idTree, tyTree, provTree, implTree, claimsTree, annsTree] =>
        return ⟨← logicalId.decode? idTree,
          ← AsmFuncType.Shape.body.decode? tyTree,
          ← (optCodec symbolProvenance).decode? provTree,
          ← implBody.decode? implTree,
          ← (Encode.listOf claimRef).decode? claimsTree,
          ← (Encode.listOf AsmFuncType.Shape.annotation).decode? annsTree⟩
      | _ => none
  recovers fn := by cases fn; simp [Encode.TotalCodec.recovers]

def callKind : Encode.TotalCodec CallKind (Shallow Wire.Cid) where
  encode
    | .call => .string "call"
    | .tail => .string "tail"
    | .indirect => .string "indirect"
  decode?
    | .string "call" => some .call
    | .string "tail" => some .tail
    | .string "indirect" => some .indirect
    | _ => none
  recovers k := by cases k <;> rfl

def objCidLink : Encode.TotalCodec Wire.Cid (Shallow Wire.Cid) where
  encode cid := .ref (.obj cid)
  decode?
    | .ref (.obj cid) => some cid
    | _ => none
  recovers _ := rfl

def rawCidLink : Encode.TotalCodec Wire.Cid (Shallow Wire.Cid) where
  encode cid := .ref (.blob cid)
  decode?
    | .ref (.blob cid) => some cid
    | _ => none
  recovers _ := rfl

def memberEntry : Encode.TotalCodec MemberEntry (Shallow Wire.Cid) where
  encode e := Encode.list.encode
    [logicalId.encode e.id, AsmFuncType.Shape.body.encode e.declaredType, objCidLink.encode e.target]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [idTree, tyTree, linkTree] =>
      return ⟨← logicalId.decode? idTree,
        ← AsmFuncType.Shape.body.decode? tyTree,
        ← objCidLink.decode? linkTree⟩
    | _ => none
  recovers e := by cases e; simp [Encode.TotalCodec.recovers]

def bagWire : Encode.TotalCodec BagWire (Shallow Wire.Cid) where
  encode w := Encode.list.encode
    [logicalId.encode w.caller, .i64 w.site, logicalId.encode w.target, callKind.encode w.kind]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [cTree, .i64 site, tTree, kTree] =>
      return ⟨← logicalId.decode? cTree, site, ← logicalId.decode? tTree, ← callKind.decode? kTree⟩
    | _ => none
  recovers w := by cases w; simp [Encode.TotalCodec.recovers]

def bagImport : Encode.TotalCodec BagImport (Shallow Wire.Cid) where
  encode i := Encode.list.encode
    [.string i.portName, logicalId.encode i.caller, .i64 i.site,
      (optCodec logicalId).encode i.target, .string i.symbol,
      AsmFuncType.Shape.body.encode i.expectedType, callKind.encode i.kind]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string name, cTree, .i64 site, tTree, .string sym, tyTree, kTree] =>
      return ⟨name, ← logicalId.decode? cTree, site, ← (optCodec logicalId).decode? tTree,
        sym, ← AsmFuncType.Shape.body.decode? tyTree, ← callKind.decode? kTree⟩
    | _ => none
  recovers i := by cases i; simp [Encode.TotalCodec.recovers]

def siteRef : Encode.TotalCodec (LogicalId × UInt64) (Shallow Wire.Cid) where
  encode p := Encode.list.encode [logicalId.encode p.1, .i64 p.2]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [idTree, .i64 site] => return (← logicalId.decode? idTree, site)
    | _ => none
  recovers p := by cases p; simp [Encode.TotalCodec.recovers]

def bagExport : Encode.TotalCodec BagExport (Shallow Wire.Cid) where
  encode e := Encode.list.encode
    [.string e.portName, logicalId.encode e.target,
      (optCodec siteRef).encode e.fromSite, .string e.symbol,
      AsmFuncType.Shape.body.encode e.exportedType]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.string name, tTree, sTree, .string sym, tyTree] =>
      return ⟨name, ← logicalId.decode? tTree, ← (optCodec siteRef).decode? sTree,
        sym, ← AsmFuncType.Shape.body.decode? tyTree⟩
    | _ => none
  recovers e := by cases e; simp [Encode.TotalCodec.recovers]

def residualRef : Encode.TotalCodec ResidualRef (Shallow Wire.Cid) where
  encode r := Encode.list.encode
    [.i64 r.owner, .string r.label, (optCodec rawCidLink).encode r.blobLink, .string r.reason]
  decode? tree := do
    match ← Encode.list.decode? tree with
    | [.i64 owner, .string label, linkTree, .string reason] =>
      return ⟨owner, label, ← (optCodec rawCidLink).decode? linkTree, reason⟩
    | _ => none
  recovers r := by cases r; simp [Encode.TotalCodec.recovers]

def bagManifest : Encode.TotalCodec BagManifest (Shallow Wire.Cid) where
  encode m := Encode.list.encode
    [.string bagVersion,
      Encode.list.encode
        [.string m.bagName,
          (optCodec CallGraph.Shape.provenance).encode m.provenance,
          (Encode.listOf memberEntry).encode m.members,
          (Encode.listOf bagWire).encode m.wires,
          (Encode.listOf bagImport).encode m.imports,
          (Encode.listOf bagExport).encode m.exports,
          (Encode.listOf residualRef).encode m.residual,
          (Encode.listOf AsmFuncType.Shape.annotation).encode m.annotations]]
  decode? tree := do
    let [.string tag, body] ← Encode.list.decode? tree | none
    if tag ≠ bagVersion then none else
      match ← Encode.list.decode? body with
      | [.string name, provTree, memTree, wireTree, impTree, expTree, resTree, annsTree] =>
        return ⟨name,
          ← (optCodec CallGraph.Shape.provenance).decode? provTree,
          ← (Encode.listOf memberEntry).decode? memTree,
          ← (Encode.listOf bagWire).decode? wireTree,
          ← (Encode.listOf bagImport).decode? impTree,
          ← (Encode.listOf bagExport).decode? expTree,
          ← (Encode.listOf residualRef).decode? resTree,
          ← (Encode.listOf AsmFuncType.Shape.annotation).decode? annsTree⟩
      | _ => none
  recovers m := by cases m; simp [Encode.TotalCodec.recovers]

end Shape

def FunctionObj.toDasl (fn : FunctionObj) : Shallow Wire.Cid :=
  Shape.functionObj.encode fn

def FunctionObj.fromDasl? (tree : Shallow Wire.Cid) : Option FunctionObj :=
  Shape.functionObj.decode? tree

def FunctionObj.wireEncode? (fn : FunctionObj) : Option ByteArray :=
  Wire.renderBounded? fn.toDasl

def FunctionObj.wireDecode? (bytes : ByteArray) : Option FunctionObj :=
  (Wire.parse? bytes).bind FunctionObj.fromDasl?

def FunctionObj.checkedWireDecode? (bytes : ByteArray) : Option CheckedFunctionObj :=
  (FunctionObj.wireDecode? bytes).bind FunctionObj.checked?

def BagManifest.toDasl (m : BagManifest) : Shallow Wire.Cid :=
  Shape.bagManifest.encode m

def BagManifest.fromDasl? (tree : Shallow Wire.Cid) : Option BagManifest :=
  Shape.bagManifest.decode? tree

def BagManifest.wireEncode? (m : BagManifest) : Option ByteArray :=
  Wire.renderBounded? m.toDasl

def BagManifest.wireDecode? (bytes : ByteArray) : Option BagManifest :=
  (Wire.parse? bytes).bind BagManifest.fromDasl?

def BagManifest.checkedWireDecode? (bytes : ByteArray) : Option CheckedBagManifest :=
  (BagManifest.wireDecode? bytes).bind BagManifest.checked?

/-! ### Content-addressed store resolver & interface-agreement checking -/

abbrev ByteStore := Wire.Cid → Option ByteArray

/-- Build a finite in-memory byte store from `(cid, bytes)` pairs. -/
def storeOfList (entries : List (Wire.Cid × ByteArray)) : ByteStore :=
  fun cid => (entries.find? (·.1 == cid)).map Prod.snd

/-- Explicit byte-integrity verification policy for the store resolver:
- `.decodeOnly`: checks link codec (`0x71`), canonical DRISL wire, schema, and
  interface agreement; delegates digest integrity to the caller's store.
- `.verifyWith check`: additionally verifies `check cid bytes = true` on every
  resolved per-function byte block (e.g. exact SHA-256 CID verification from
  `Silmaril.Formats.Dasl.FunctionBag.Sha256`). -/
inductive IntegrityPolicy where
  | decodeOnly
  | verifyWith (check : Wire.Cid → ByteArray → Bool)

def IntegrityPolicy.check : IntegrityPolicy → Wire.Cid → ByteArray → Bool
  | .decodeOnly, _, _ => true
  | .verifyWith f, cid, bytes => f cid bytes

def IntegrityPolicy.Satisfied : IntegrityPolicy → Wire.Cid → ByteArray → Prop
  | .decodeOnly, _, _ => True
  | .verifyWith check, cid, bytes => check cid bytes = true

inductive ResolveError where
  | invalidManifest
  | badLinkCodec (id : LogicalId) (cid : Wire.Cid)
  | danglingLink (id : LogicalId) (cid : Wire.Cid)
  | digestMismatch (id : LogicalId) (cid : Wire.Cid)
  | invalidWire (id : LogicalId) (cid : Wire.Cid)
  | foreignOrBadSchema (id : LogicalId) (cid : Wire.Cid)
  | invalidFunctionObj (id : LogicalId) (cid : Wire.Cid)
  | idMismatch (expected actual : LogicalId) (cid : Wire.Cid)
  | interfaceMismatch (id : LogicalId) (cid : Wire.Cid)
  | irValidationFailed (id : LogicalId) (err : DialectError)
  deriving DecidableEq

/-- Resolve a single manifest member entry against `store` under `integrity` and
optional IR dialect policy `irPolicy`, checking link codec, byte presence,
optional CID-bytes integrity check, canonical DRISL wire,
`silmaril/asm-function/v1` schema, `FunctionObj.WF`, logical ID equality, exact
ABI/type interface agreement, and IR dialect validity. -/
def resolveMember (integrity : IntegrityPolicy) (irPolicy : Option DecodePolicy)
    (store : ByteStore) (entry : MemberEntry) : Except ResolveError FunctionObj :=
  if !decide (Wire.IsObjectCid entry.target) then
    .error (.badLinkCodec entry.id entry.target)
  else
    match store entry.target with
    | none => .error (.danglingLink entry.id entry.target)
    | some bytes =>
      if !integrity.check entry.target bytes then
        .error (.digestMismatch entry.id entry.target)
      else
        match Wire.parse? bytes with
        | none => .error (.invalidWire entry.id entry.target)
        | some tree =>
          match FunctionObj.fromDasl? tree with
          | none => .error (.foreignOrBadSchema entry.id entry.target)
          | some fn =>
            if !fn.check then
              .error (.invalidFunctionObj entry.id entry.target)
            else if fn.id ≠ entry.id then
              .error (.idMismatch entry.id fn.id entry.target)
            else if fn.funcType ≠ entry.declaredType then
              .error (.interfaceMismatch entry.id entry.target)
            else
              match irPolicy, fn.impl.envelope? with
              | some policy, some env =>
                match decodeIr policy env with
                | .ok _ => .ok fn
                | .error err => .error (.irValidationFailed entry.id err)
              | _, _ => .ok fn

def resolveMembers (integrity : IntegrityPolicy) (irPolicy : Option DecodePolicy)
    (store : ByteStore) : List MemberEntry → Except ResolveError (List (MemberEntry × FunctionObj))
  | [] => .ok []
  | entry :: rest =>
    match resolveMember integrity irPolicy store entry with
    | .error err => .error err
    | .ok fn =>
      match resolveMembers integrity irPolicy store rest with
      | .error err => .error err
      | .ok tail => .ok ((entry, fn) :: tail)

theorem resolveMembers_map_fst {integrity : IntegrityPolicy} {irPolicy : Option DecodePolicy}
    {store : ByteStore} :
    ∀ {members : List MemberEntry} {pairs : List (MemberEntry × FunctionObj)},
      resolveMembers integrity irPolicy store members = .ok pairs →
      pairs.map Prod.fst = members
  | [], pairs, h => by simp [resolveMembers] at h; subst h; rfl
  | entry :: rest, pairs, h => by
    unfold resolveMembers at h
    cases h1 : resolveMember integrity irPolicy store entry with
    | error _ => simp [h1] at h
    | ok fn =>
      simp only [h1] at h
      cases h2 : resolveMembers integrity irPolicy store rest with
      | error _ => simp [h2] at h
      | ok tail =>
        simp only [h2] at h
        injection h with heq
        subst heq
        simp [resolveMembers_map_fst h2]

/-- A bag whose manifest is well-formed and every member CID has resolved to a
checked `FunctionObj` agreeing on logical identity and ABI/type interface. -/
structure ResolvedBag (manifest : BagManifest) where
  manifestWF : manifest.WF
  entries : List (MemberEntry × FunctionObj)
  covers : entries.map Prod.fst = manifest.members

def ResolvedBag.lookup {manifest : BagManifest} (rb : ResolvedBag manifest)
    (id : LogicalId) : Option FunctionObj :=
  (rb.entries.find? (·.1.id == id)).map Prod.snd

theorem ResolvedBag.lookup_isSome_of_mem {manifest : BagManifest} (rb : ResolvedBag manifest)
    {fid : Silmaril.Semantics.FunctionBag.FunctionId} (hmem : fid ∈ manifest.toShape.members) :
    ∃ p ∈ rb.entries, p.1.id.toFunctionId = fid := by
  simp only [BagManifest.toShape, List.mem_map] at hmem
  obtain ⟨entry, hentry, hfid⟩ := hmem
  have hentry' : entry ∈ rb.entries.map Prod.fst := rb.covers.symm ▸ hentry
  obtain ⟨p, hp, hpfst⟩ := List.mem_map.mp hentry'
  exact ⟨p, hp, hpfst.symm ▸ hfid⟩

/-- Materialize a `Silmaril.Semantics.FunctionBag.Bag` from a resolved DASL bag.
Each inventoried `FunctionId` maps directly to its resolved `FunctionObj`. -/
def ResolvedBag.toFunctionBag {manifest : BagManifest} (rb : ResolvedBag manifest) :
    Silmaril.Semantics.FunctionBag.Bag manifest.toShape FunctionObj ResidualRef where
  body f :=
    match h : rb.entries.find? (fun p => p.1.id.toFunctionId == f.val) with
    | some p => p.2
    | none =>
      absurd h (by
        obtain ⟨p, hp, hfid⟩ := rb.lookup_isSome_of_mem f.property
        intro hnone
        have := List.find?_eq_none.mp hnone p hp
        simp [hfid] at this)
  residual := manifest.residual

/-- Resolve a complete DASL function bag manifest against `store`. -/
def resolveBag (integrity : IntegrityPolicy) (irPolicy : Option DecodePolicy)
    (store : ByteStore) (manifest : BagManifest) : Except ResolveError (ResolvedBag manifest) :=
  if hwf : manifest.WF then
    match hres : resolveMembers integrity irPolicy store manifest.members with
    | .error err => .error err
    | .ok entries => .ok ⟨hwf, entries, resolveMembers_map_fst hres⟩
  else
    .error .invalidManifest

end Silmaril.Formats.Dasl.FunctionBag
