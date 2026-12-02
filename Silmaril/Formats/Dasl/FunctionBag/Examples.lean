module

public import Silmaril.Formats.Dasl.AsmFuncType.Thms
public import Silmaril.Formats.Dasl.BasicIr.Thms
public import Silmaril.Formats.Dasl.CallGraph.Defs
public import Silmaril.Formats.Dasl.FunctionBag.Thms

/-! # Kernel-checked positive and negative tests for DASL assembly types, basic IR, and function bags

Exercises value and canonical DRISL wire round-trips, mutually recursive bags
with acyclic content links, dialect extensibility without envelope changes, and
malformed/foreign/dangling/tampered/mismatched rejection cases.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.FunctionBag.Examples

open Silmaril.Formats.Cbor
open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag

/-! ### Deterministic test CIDs (codec 0x71 object vs 0x55 raw blob) -/

def digestOfByte (b : UInt8) : List UInt8 := List.replicate 32 b

theorem digestOfByte_len (b : UInt8) : (digestOfByte b).length = 32 := by
  simp [digestOfByte]

def objCid (b : UInt8) : Wire.Cid := mkObjectCid (digestOfByte b) (digestOfByte_len b)
def blobCid (b : UInt8) : Wire.Cid := mkRawCid (digestOfByte b) (digestOfByte_len b)

/-- Canonical wire bytes emitted by the DRISL model for a shallow tree. -/
def canonicalBytes (tree : Shallow Wire.Cid) : ByteArray :=
  (Wire.canonicalModel tree).encode.toByteArray

/-! ### 1. Positive `AsmFuncType` checks and wire round-trips -/

theorem sysvVoidToI32Pure_wf : (sysvVoidToI32Pure).WF := by decide +kernel
theorem sysvPtrToI32ReadOnly_wf : (sysvPtrToI32ReadOnly).WF := by decide +kernel
theorem sysvI64ToI32Pure_wf : (sysvI64ToI32Pure).WF := by decide +kernel
theorem sysvPtrToVoidReadWrite_wf : (sysvPtrToVoidReadWrite).WF := by decide +kernel

def checkedVoidI32 : CheckedFuncType := ⟨sysvVoidToI32Pure, sysvVoidToI32Pure_wf⟩

theorem checkedVoidI32_wire_encodes :
    AsmFuncType.wireEncode? checkedVoidI32 = some (canonicalBytes (AsmFuncType.toDasl checkedVoidI32)) := by
  have hlinks : Drisl.links (Wire.toOrdered (AsmFuncType.toDasl (Ref := Link Wire.Cid) (Name := Empty) checkedVoidI32)) = [] := by
    decide
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered (AsmFuncType.toDasl checkedVoidI32)), Wire.ValidLink l := by
    simp [hlinks]
  have hbound : (Wire.canonicalModel (AsmFuncType.toDasl checkedVoidI32)).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact (wire_canonical_pair _ hvalid hbound rfl).1

theorem checkedVoidI32_wire_decodes :
    AsmFuncType.wireDecode? (canonicalBytes (AsmFuncType.toDasl checkedVoidI32)) = some checkedVoidI32 :=
  AsmFuncType.wire_roundtrip checkedVoidI32_wire_encodes

/-! ### 2. Negative `AsmFuncType` validation checks -/

/-- Clobbered and preserved register overlap (`rax` in both) is rejected. -/
def badOverlapType : FuncType :=
  { sysvVoidToI32Pure with
    abi := { sysvVoidToI32Pure.abi with clobbered := [.rax], preserved := [.rax, .rbx] } }

theorem badOverlapType_rejected : badOverlapType.check = false := by decide +kernel

/-- Return register (`rax`) declared preserved is rejected. -/
def badReturnPreservedType : FuncType :=
  { sysvVoidToI32Pure with
    abi := { sysvVoidToI32Pure.abi with clobbered := [], preserved := [.rax, .rbx] } }

theorem badReturnPreservedType_rejected : badReturnPreservedType.check = false := by decide +kernel

/-- Parameter arity mismatch between `TypeSig` and `AbiBinding` is rejected. -/
def badArityType : FuncType :=
  { sysvPtrToI32ReadOnly with abi := { sysvPtrToI32ReadOnly.abi with paramLocs := [] } }

theorem badArityType_rejected : badArityType.check = false := by decide +kernel

/-- Width incompatibility (`ptr` bound to 32-bit register) is rejected. -/
def badWidthType : FuncType :=
  { sysvPtrToI32ReadOnly with abi := { sysvPtrToI32ReadOnly.abi with paramLocs := [.reg .rdi 32] } }

theorem badWidthType_rejected : badWidthType.check = false := by decide +kernel

/-- Binding `rsp` as a scalar value register is rejected. -/
def badRspParamType : FuncType :=
  { sysvPtrToI32ReadOnly with abi := { sysvPtrToI32ReadOnly.abi with paramLocs := [.reg .rsp 64] } }

theorem badRspParamType_rejected : badRspParamType.check = false := by decide +kernel

/-- Non-canonical unsorted clobbered register order is rejected. -/
def badUnsortedRegsType : FuncType :=
  { sysvVoidToI32Pure with
    abi := { sysvVoidToI32Pure.abi with clobbered := [.rcx, .rax], preserved := [.rbx] } }

theorem badUnsortedRegsType_rejected : badUnsortedRegsType.check = false := by decide +kernel

/-- Duplicate annotation keys are rejected. -/
def badDupAnnType : FuncType :=
  sysvVoidToI32Pure [⟨"note", "a"⟩, ⟨"note", "b"⟩]

theorem badDupAnnType_rejected : badDupAnnType.check = false := by
  rw [FuncType.check, decide_eq_false_iff_not]
  intro h
  have hc := h.2.2.2.2.2.2.2.2.2.2.2
  simp [badDupAnnType, sysvVoidToI32Pure] at hc

/-- Unknown top-level version tag for `AsmFuncType` is rejected. -/
theorem asmFuncType_unknown_version_rejected :
    AsmFuncType.fromDasl?
      (Encode.list.encode [.string "silmaril/asm-func-type/v99",
        AsmFuncType.Shape.body.encode sysvVoidToI32Pure] : Shallow Wire.Cid) = none := by
  decide +kernel

/-- Unknown calling convention tag is rejected. -/
theorem asmFuncType_unknown_conv_rejected :
    AsmFuncType.Shape.callingConv.decode? (.string "win64" : Shallow Wire.Cid) = none := rfl

/-! ### 3. Positive & negative `BasicIr` checks (scalar-expr, scalar-cfg, opaque, extensibility) -/

def constOneExpr : ScalarExpr := .constI32 1
def constOneEnv : IrEnvelope :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ [pureNoMemExt] constOneExpr

theorem constOneEnv_strict_ok :
    decodeIr .strict constOneEnv = .ok (.scalarExpr constOneExpr) := rfl

theorem constOneEnv_wire_roundtrip :
    IrEnvelope.wireDecode? (canonicalBytes (BasicIr.Shape.envelope.encode constOneEnv)) =
      some constOneEnv := by
  have hlinks : Drisl.links (Wire.toOrdered (BasicIr.Shape.envelope.encode constOneEnv)) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered (BasicIr.Shape.envelope.encode constOneEnv)),
      Wire.ValidLink l := by simp [hlinks]
  have hbound : (Wire.canonicalModel (BasicIr.Shape.envelope.encode constOneEnv)).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact BasicIr.envelope_wire_roundtrip (wire_canonical_pair _ hvalid hbound rfl).1

def loadSwapExpr : ScalarExpr := .bswap32 (.loadLE32 (.param 0))
def loadSwapEnv : IrEnvelope :=
  scalarExprDialect.encodeEnvelope ⟨[.ptr], [.i32]⟩ [] loadSwapExpr

theorem loadSwapEnv_strict_ok :
    decodeIr .strict loadSwapEnv = .ok (.scalarExpr loadSwapExpr) := rfl

/-- Critical extension `pure-no-mem/v1` rejects a memory-reading `loadLE32` expression. -/
def loadSwapBadPureEnv : IrEnvelope :=
  scalarExprDialect.encodeEnvelope ⟨[.ptr], [.i32]⟩ [pureNoMemExt] loadSwapExpr

theorem loadSwap_rejected_under_pureNoMem :
    decodeIr .strict loadSwapBadPureEnv = .error .payloadInvalid := rfl

/-- Unrecognized critical extension MUST be rejected. -/
def unknownCriticalEnv : IrEnvelope :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ ["simd-avx512/v1"] constOneExpr

theorem unknown_critical_ext_rejected :
    decodeIr .strict unknownCriticalEnv = .error (.unsupportedCriticalExt "simd-avx512/v1") := rfl

/-- Unrecognized IR dialect tag MUST be rejected. -/
def unknownDialectEnv : IrEnvelope :=
  ⟨"vendor/llvm-ir/v1", 1, ⟨[], [.i32]⟩, [], .string "ret i32 1", []⟩

theorem unknown_dialect_rejected :
    decodeIr .strict unknownDialectEnv = .error (.unknownDialect "vendor/llvm-ir/v1") := rfl

/-- Unknown scalar expression op tag fails payload decoding. -/
theorem unknown_scalar_op_rejected :
    ScalarExpr.decode? (Encode.list.encode [.string "udiv", .string "w32", .i64 1, .i64 2] :
      Shallow Wire.Cid) = none := rfl

/-- Out-of-bounds parameter index and type mismatch fail `ScalarExpr.WF`. -/
def badParamExprEnv : IrEnvelope :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ [] (.param 0)

def badTypeAddEnv : IrEnvelope :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ [] (.add .w32 (.constI64 1) (.constI32 2))

theorem bad_param_expr_rejected :
    decodeIr .strict badParamExprEnv = .error .payloadInvalid := rfl

theorem bad_type_add_rejected :
    decodeIr .strict badTypeAddEnv = .error .payloadInvalid := rfl

/-- Tiny 3-block diamond SSA CFG (`i64 -> i32`) accepted under `"acyclic/v1"`. -/
def diamondCfg : ScalarCfg where
  blocks :=
    [⟨0, [⟨0, .i64⟩],
       [⟨1, .i64, .constI64 10⟩, ⟨2, .bool, .ule .w64 0 1⟩],
       .condBr 2 1 [] 2 []⟩,
     ⟨1, [], [⟨3, .i32, .constI32 1⟩], .ret (some 3)⟩,
     ⟨2, [], [⟨4, .i32, .constI32 0⟩], .ret (some 4)⟩]

def diamondCfgEnv : IrEnvelope :=
  scalarCfgDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ [acyclicExt] diamondCfg

theorem diamondCfg_strict_ok :
    decodeIr .strict diamondCfgEnv = .ok (.scalarCfg diamondCfg) := by
  have hwf : ScalarCfg.WF ⟨[.i64], [.i32]⟩ [acyclicExt] diamondCfg := by decide +kernel
  have hdec := dialect_roundtrip scalarCfgDialect ⟨[.i64], [.i32]⟩ [acyclicExt] diamondCfg []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hwf
  have henv : diamondCfgEnv.WF :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : diamondCfgEnv.dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  exact congrArg (Except.map DecodedIr.scalarCfg) hdec

theorem diamondCfg_wire_roundtrip :
    IrEnvelope.wireDecode? (canonicalBytes (BasicIr.Shape.envelope.encode diamondCfgEnv)) =
      some diamondCfgEnv := by
  have hlinks : Drisl.links (Wire.toOrdered (BasicIr.Shape.envelope.encode diamondCfgEnv)) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered (BasicIr.Shape.envelope.encode diamondCfgEnv)),
      Wire.ValidLink l := by simp [hlinks]
  have hbound : (Wire.canonicalModel (BasicIr.Shape.envelope.encode diamondCfgEnv)).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact BasicIr.envelope_wire_roundtrip (wire_canonical_pair _ hvalid hbound rfl).1

/-- Cyclic CFG (back-edge `bb1 -> bb0`) is rejected under `"acyclic/v1"`, accepted without it. -/
def loopCfg : ScalarCfg where
  blocks :=
    [⟨0, [⟨0, .i64⟩], [], .br 1 [0]⟩,
     ⟨1, [⟨1, .i64⟩], [], .br 0 [1]⟩]

def loopCfgAcyclicEnv : IrEnvelope :=
  scalarCfgDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ [acyclicExt] loopCfg

def loopCfgGeneralEnv : IrEnvelope :=
  scalarCfgDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ [] loopCfg

theorem loopCfg_rejected_under_acyclic :
    decodeIr .strict loopCfgAcyclicEnv = .error .payloadInvalid := by
  have hnotwf : ¬ ScalarCfg.WF ⟨[.i64], [.i32]⟩ [acyclicExt] loopCfg := by decide +kernel
  have henv : loopCfgAcyclicEnv.WF :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : loopCfgAcyclicEnv.dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  unfold DialectSpec.decodeEnvelope
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp [loopCfgAcyclicEnv, DialectSpec.encodeEnvelope, scalarCfgDialect, firstUnsupportedExt,
    CfgShape.scalarCfg.recovers, hnotwf, Except.map]

theorem loopCfg_accepted_without_acyclic :
    decodeIr .strict loopCfgGeneralEnv = .ok (.scalarCfg loopCfg) := by
  have hwf : ScalarCfg.WF ⟨[.i64], [.i32]⟩ [] loopCfg := by decide +kernel
  have hdec := dialect_roundtrip scalarCfgDialect ⟨[.i64], [.i32]⟩ [] loopCfg []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hwf
  have henv : loopCfgGeneralEnv.WF :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : loopCfgGeneralEnv.dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  exact congrArg (Except.map DecodedIr.scalarCfg) hdec

/-- Undefined SSA value use in `ScalarCfg` is rejected. -/
def undefVarCfg : ScalarCfg where
  blocks := [⟨0, [], [⟨1, .i32, .add .w32 99 99⟩], .ret (some 1)⟩]

theorem undefVarCfg_rejected :
    decodeIr .strict (scalarCfgDialect.encodeEnvelope ⟨[], [.i32]⟩ [] undefVarCfg) =
      .error .payloadInvalid := by
  have hnotwf : ¬ ScalarCfg.WF ⟨[], [.i32]⟩ [] undefVarCfg := by decide +kernel
  have henv : (scalarCfgDialect.encodeEnvelope ⟨[], [.i32]⟩ [] undefVarCfg).WF :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : (scalarCfgDialect.encodeEnvelope ⟨[], [.i32]⟩ [] undefVarCfg).dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  unfold DialectSpec.decodeEnvelope
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp [DialectSpec.encodeEnvelope, scalarCfgDialect, firstUnsupportedExt,
    CfgShape.scalarCfg.recovers, hnotwf, Except.map]

/-- Branch argument type mismatch (`i64` passed to `i32` block param) is rejected. -/
def badBranchArgCfg : ScalarCfg where
  blocks :=
    [⟨0, [⟨0, .i64⟩], [], .br 1 [0]⟩,
     ⟨1, [⟨1, .i32⟩], [], .ret (some 1)⟩]

theorem badBranchArgCfg_rejected :
    decodeIr .strict (scalarCfgDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ [] badBranchArgCfg) =
      .error .payloadInvalid := by
  have hnotwf : ¬ ScalarCfg.WF ⟨[.i64], [.i32]⟩ [] badBranchArgCfg := by decide +kernel
  have henv : (scalarCfgDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ [] badBranchArgCfg).WF :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : (scalarCfgDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ [] badBranchArgCfg).dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  unfold DialectSpec.decodeEnvelope
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp [DialectSpec.encodeEnvelope, scalarCfgDialect, firstUnsupportedExt,
    CfgShape.scalarCfg.recovers, hnotwf, Except.map]

/-- Explicit opaque IR is rejected under `.strict` and admitted under `.allowOpaque`. -/
def sampleOpaque : OpaqueBody := ⟨"untranslated switch dispatch", "x86-64/raw"⟩
def sampleOpaqueEnv : IrEnvelope :=
  opaqueDialect.encodeEnvelope ⟨[.ptr], []⟩ [] sampleOpaque

theorem opaque_rejected_strict :
    decodeIr .strict sampleOpaqueEnv = .error .opaqueRejected := rfl

theorem opaque_accepted_allowOpaque :
    decodeIr .allowOpaque sampleOpaqueEnv = .ok (.opaque sampleOpaque) := rfl

/-- Extensibility proof: a third external dialect plugs into `IrEnvelope` without
altering `IrEnvelope` or its wire codec. -/
def toyConstDialect : DialectSpec UInt64 where
  tag := "example/ir/const-tag/v1"
  profileVersion := 1
  supportedCritical := []
  codec := Encode.bits
  WF sig _ _ := sig.returns = [.i64]
  decWF := fun _ _ _ => inferInstance

def toyEnv : IrEnvelope := toyConstDialect.encodeEnvelope ⟨[], [.i64]⟩ [] 42

theorem toyDialect_wire_roundtrip :
    (IrEnvelope.wireDecode? (canonicalBytes (BasicIr.Shape.envelope.encode toyEnv))).bind
      (fun e => (toyConstDialect.decodeEnvelope e).toOption) = some 42 := by
  have hlinks : Drisl.links (Wire.toOrdered (BasicIr.Shape.envelope.encode toyEnv)) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered (BasicIr.Shape.envelope.encode toyEnv)),
      Wire.ValidLink l := by simp [hlinks]
  have hbound : (Wire.canonicalModel (BasicIr.Shape.envelope.encode toyEnv)).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  have hdec : IrEnvelope.wireDecode? (canonicalBytes (BasicIr.Shape.envelope.encode toyEnv)) =
      some toyEnv :=
    BasicIr.envelope_wire_roundtrip (wire_canonical_pair _ hvalid hbound rfl).1
  rw [hdec]
  decide

/-! ### 4. Mutually recursive bag with cyclic logical wires and acyclic content links -/

def pingId : LogicalId := ⟨0, 1⟩
def pongId : LogicalId := ⟨0, 2⟩

def pingObj : FunctionObj where
  id := pingId
  funcType := sysvVoidToI32Pure
  provenance := none
  impl := .paired .x86_64 ⟨#[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]⟩ false constOneEnv
  claims := []
  annotations := []

def pongObj : FunctionObj where
  id := pongId
  funcType := sysvVoidToI32Pure
  provenance := none
  impl := .ir constOneEnv
  claims := []
  annotations := []

def pingCid : Wire.Cid := objCid 0x11
def pongCid : Wire.Cid := objCid 0x22
def cyclicBagCid : Wire.Cid := objCid 0x33

def pingBytes : ByteArray := canonicalBytes pingObj.toDasl
def pongBytes : ByteArray := canonicalBytes pongObj.toDasl

theorem pingBytes_pair :
    pingObj.wireEncode? = some pingBytes ∧ Wire.parse? pingBytes = some pingObj.toDasl := by
  have hlinks : Drisl.links (Wire.toOrdered pingObj.toDasl) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered pingObj.toDasl), Wire.ValidLink l := by
    simp [hlinks]
  have hbound : (Wire.canonicalModel pingObj.toDasl).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact wire_canonical_pair _ hvalid hbound rfl

theorem pongBytes_pair :
    pongObj.wireEncode? = some pongBytes ∧ Wire.parse? pongBytes = some pongObj.toDasl := by
  have hlinks : Drisl.links (Wire.toOrdered pongObj.toDasl) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered pongObj.toDasl), Wire.ValidLink l := by
    simp [hlinks]
  have hbound : (Wire.canonicalModel pongObj.toDasl).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact wire_canonical_pair _ hvalid hbound rfl

def cyclicStore : ByteStore := storeOfList [(pingCid, pingBytes), (pongCid, pongBytes)]

/-- Mutually recursive bag: `ping -> ping`, `ping -> pong`, `pong -> ping` in
logical `wires`, while content links point strictly downward to `pingCid`, `pongCid`. -/
def cyclicBag : BagManifest where
  bagName := "mutual-recursion-example"
  provenance := none
  members :=
    [⟨pingId, sysvVoidToI32Pure, pingCid⟩,
     ⟨pongId, sysvVoidToI32Pure, pongCid⟩]
  wires :=
    [⟨pingId, 0x0, pingId, .call⟩,
     ⟨pingId, 0x5, pongId, .call⟩,
     ⟨pongId, 0x0, pingId, .tail⟩]
  imports := []
  exports := [⟨"ping", pingId, none, "ping", sysvVoidToI32Pure⟩]
  residual := [⟨0, "pad-0", some (blobCid 0x99), "alignment padding"⟩]
  annotations := []

theorem cyclicBag_wf : cyclicBag.WF := by decide +kernel

theorem cyclicBag_shape_valid : cyclicBag.toShape.Valid :=
  bagManifest_wf_toShape_valid cyclicBag_wf

theorem cyclicBag_wire_roundtrip :
    BagManifest.wireDecode? (canonicalBytes cyclicBag.toDasl) = some cyclicBag := by
  have hlinks : Drisl.links (Wire.toOrdered cyclicBag.toDasl) =
      [.obj pingCid, .obj pongCid, .blob (blobCid 0x99)] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered cyclicBag.toDasl), Wire.ValidLink l := by
    rw [hlinks]
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl
  have hbound : (Wire.canonicalModel cyclicBag.toDasl).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact bagManifest_wire_roundtrip (wire_canonical_pair _ hvalid hbound rfl).1

/-- Concrete integrity policy matching our two test CIDs against their exact bytes. -/
def cyclicIntegrity : IntegrityPolicy :=
  .verifyWith fun cid bs =>
    (cid == pingCid && bs == pingBytes) || (cid == pongCid && bs == pongBytes)

theorem cyclicBag_resolves_strict :
    ∃ rb, resolveBag cyclicIntegrity (some .strict) cyclicStore cyclicBag = .ok rb ∧
      rb.lookup pingId = some pingObj ∧ rb.lookup pongId = some pongObj := by
  have h1 : resolveMember cyclicIntegrity (some .strict) cyclicStore
      ⟨pingId, sysvVoidToI32Pure, pingCid⟩ = .ok pingObj := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid pingCid := rfl
    have hst : cyclicStore pingCid = some pingBytes := by simp [cyclicStore, storeOfList]
    have hint : cyclicIntegrity.check pingCid pingBytes = true := by
      simp [cyclicIntegrity, IntegrityPolicy.check]
    have hwf : pingObj.check = true := by decide
    have hid : pingObj.id = pingId := rfl
    have hty : pingObj.funcType = sysvVoidToI32Pure := rfl
    have henv : pingObj.impl.envelope? = some constOneEnv := rfl
    simp [hobj, hst, hint, pingBytes_pair.2, functionObj_dasl_roundtrip, hwf, hid, hty, henv,
      constOneEnv_strict_ok]
  have h2 : resolveMember cyclicIntegrity (some .strict) cyclicStore
      ⟨pongId, sysvVoidToI32Pure, pongCid⟩ = .ok pongObj := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid pongCid := rfl
    have hne : (pingCid == pongCid) = false := by decide
    have hst : cyclicStore pongCid = some pongBytes := by
      simp [cyclicStore, storeOfList, List.find?, hne]
    have hint : cyclicIntegrity.check pongCid pongBytes = true := by
      simp [cyclicIntegrity, IntegrityPolicy.check]
    have hwf : pongObj.check = true := by decide
    have hid : pongObj.id = pongId := rfl
    have hty : pongObj.funcType = sysvVoidToI32Pure := rfl
    have henv : pongObj.impl.envelope? = some constOneEnv := rfl
    simp [hobj, hst, hint, pongBytes_pair.2, functionObj_dasl_roundtrip, hwf, hid, hty, henv,
      constOneEnv_strict_ok]
  have hres : resolveMembers cyclicIntegrity (some .strict) cyclicStore cyclicBag.members =
      .ok [(⟨pingId, sysvVoidToI32Pure, pingCid⟩, pingObj),
           (⟨pongId, sysvVoidToI32Pure, pongCid⟩, pongObj)] := by
    simp [cyclicBag, resolveMembers, h1, h2]
  refine ⟨⟨cyclicBag_wf, _, resolveMembers_map_fst hres⟩, resolveBag_eq_ok_of_members cyclicBag_wf hres, ?_, ?_⟩
  · simp [ResolvedBag.lookup]
  · have hne : (pingId == pongId) = false := by decide
    simp [ResolvedBag.lookup, hne]

/-- Concrete DASL `Store` for `cyclicBag`: manifest -> {pingCid, pongCid},
with no outgoing `Link.obj` edges from `pingObj` or `pongObj`, proving the
content-link graph is strictly acyclic despite the 2-cycle in `cyclicBag.wires`. -/
def cyclicDaslStore : Store Wire.Cid where
  objects c tree :=
    (c = cyclicBagCid ∧ tree = cyclicBag.toDasl) ∨
    (c = pingCid ∧ tree = pingObj.toDasl) ∨
    (c = pongCid ∧ tree = pongObj.toDasl)
  blobs _ _ := False

theorem pingObj_no_obj_links (child : Wire.Cid) :
    Link.obj child ∉ pingObj.toDasl.directLinks := by
  rw [mem_directLinks_iff_mem_drisl_links]
  have h : Drisl.links (Wire.toOrdered pingObj.toDasl) = [] := rfl
  simp [h]

theorem pongObj_no_obj_links (child : Wire.Cid) :
    Link.obj child ∉ pongObj.toDasl.directLinks := by
  rw [mem_directLinks_iff_mem_drisl_links]
  have h : Drisl.links (Wire.toOrdered pongObj.toDasl) = [] := rfl
  simp [h]

theorem cyclicBag_no_self_link :
    Link.obj cyclicBagCid ∉ cyclicBag.toDasl.directLinks := by
  rw [mem_directLinks_iff_mem_drisl_links]
  have h : Drisl.links (Wire.toOrdered cyclicBag.toDasl) =
      [.obj pingCid, .obj pongCid, .blob (blobCid 0x99)] := rfl
  rw [h]
  decide

theorem cyclicBag_object_links_acyclic :
    ∀ c, ¬ _root_.Relation.TransGen (fun parent child => Depends cyclicDaslStore child parent) c c := by
  apply depthOne_store_depends_acyclic (manifestCid := cyclicBagCid)
  · intro c tree hne hobj child
    rcases hobj with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · exact pingObj_no_obj_links child
    · exact pongObj_no_obj_links child
  · intro tree hobj
    have h1 : cyclicBagCid ≠ pingCid := by decide
    have h2 : cyclicBagCid ≠ pongCid := by decide
    rcases hobj with ⟨_, rfl⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
    · exact cyclicBag_no_self_link
    · exact absurd heq h1
    · exact absurd heq h2

/-! ### 5. Negative resolver, malformed/foreign payload, dangling link, and mismatch tests -/

/-- Unknown top-level bag version tag is rejected. -/
theorem bag_unknown_version_rejected :
    BagManifest.fromDasl?
      (Encode.list.encode [.string "silmaril/function-bag/v99", .null] : Shallow Wire.Cid) = none := by
  decide +kernel

/-- Dangling CID link (absent from store) fails with `.danglingLink`. -/
def emptyStore : ByteStore := fun _ => none

theorem dangling_link_rejected :
    resolveBag .decodeOnly (some .strict) emptyStore cyclicBag =
      .error (.danglingLink pingId pingCid) := by
  have h1 : resolveMember .decodeOnly (some .strict) emptyStore
      ⟨pingId, sysvVoidToI32Pure, pingCid⟩ = .error (.danglingLink pingId pingCid) := by
    simp [resolveMember, emptyStore, Wire.IsObjectCid, pingCid, objCid, mkObjectCid,
      objectCidBytesOfDigest]
  exact resolveBag_eq_error_of_members cyclicBag_wf (by simp [cyclicBag, resolveMembers, h1])

/-- Raw blob CID (`0x55`) placed in a member target slot fails both `WF` and `resolveMember`. -/
def rawCidMember : MemberEntry := ⟨pingId, sysvVoidToI32Pure, blobCid 0x44⟩

theorem raw_cid_in_member_rejected_wf :
    ({ cyclicBag with members := [rawCidMember] } : BagManifest).check = false := by
  decide +kernel

theorem raw_cid_in_member_rejected_resolve :
    resolveMember .decodeOnly (some .strict) emptyStore rawCidMember =
      .error (.badLinkCodec pingId (blobCid 0x44)) := by
  have hnot : ¬ Wire.IsObjectCid (blobCid 0x44) := by
    simp [Wire.IsObjectCid, blobCid, mkRawCid, rawCidBytesOfDigest]
  simp [resolveMember, rawCidMember, hnot]

/-- Malformed / noncanonical CBOR bytes (indefinite-length array `0x9f 0xff`) fail with `.invalidWire`. -/
def malformedCborStore : ByteStore :=
  storeOfList [(pingCid, ⟨#[0x9f, 0xff]⟩), (pongCid, pongBytes)]

theorem malformed_wire_rejected :
    resolveBag .decodeOnly (some .strict) malformedCborStore cyclicBag =
      .error (.invalidWire pingId pingCid) := by
  have hbad : Wire.parse? ⟨#[0x9f, 0xff]⟩ = none := by decide +kernel
  have h1 : resolveMember .decodeOnly (some .strict) malformedCborStore
      ⟨pingId, sysvVoidToI32Pure, pingCid⟩ = .error (.invalidWire pingId pingCid) := by
    simp [resolveMember, malformedCborStore, storeOfList, IntegrityPolicy.check, hbad,
      Wire.IsObjectCid, pingCid, objCid, mkObjectCid, objectCidBytesOfDigest]
  exact resolveBag_eq_error_of_members cyclicBag_wf (by simp [cyclicBag, resolveMembers, h1])

/-- Foreign DASL payload: a valid canonical `silmaril/call-graph/v1` wire object stored at a
member's CID fails with `.foreignOrBadSchema` (NOT `.invalidWire`). -/
def foreignCallGraph : CallGraph.Graph where
  provenance := ⟨String.ofList (List.replicate 64 '0'), "m/v1", "s/v1"⟩
  nodes := []
  sites := []

theorem foreignCallGraph_wf : foreignCallGraph.WF := by decide +kernel

def foreignCallGraphTree : Shallow Wire.Cid :=
  CallGraph.toDasl ⟨foreignCallGraph, foreignCallGraph_wf⟩

def foreignCallGraphWire : ByteArray := canonicalBytes foreignCallGraphTree

theorem foreignCallGraphWire_parses :
    Wire.parse? foreignCallGraphWire = some foreignCallGraphTree := by
  have hlinks : Drisl.links (Wire.toOrdered foreignCallGraphTree) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered foreignCallGraphTree), Wire.ValidLink l := by
    simp [hlinks]
  have hbound : (Wire.canonicalModel foreignCallGraphTree).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact (wire_canonical_pair _ hvalid hbound rfl).2

def foreignPayloadStore : ByteStore :=
  storeOfList [(pingCid, foreignCallGraphWire), (pongCid, pongBytes)]

theorem foreign_payload_rejected :
    resolveBag .decodeOnly (some .strict) foreignPayloadStore cyclicBag =
      .error (.foreignOrBadSchema pingId pingCid) := by
  have hnotfn : FunctionObj.fromDasl? foreignCallGraphTree = none := rfl
  have h1 : resolveMember .decodeOnly (some .strict) foreignPayloadStore
      ⟨pingId, sysvVoidToI32Pure, pingCid⟩ = .error (.foreignOrBadSchema pingId pingCid) := by
    simp [resolveMember, foreignPayloadStore, storeOfList, IntegrityPolicy.check,
      foreignCallGraphWire_parses, hnotfn, Wire.IsObjectCid, pingCid, objCid, mkObjectCid,
      objectCidBytesOfDigest]
  exact resolveBag_eq_error_of_members cyclicBag_wf (by simp [cyclicBag, resolveMembers, h1])

/-- Tampered bytes failing integrity check return `.digestMismatch`. -/
def tamperedStore : ByteStore :=
  storeOfList [(pingCid, pongBytes), (pongCid, pongBytes)]

theorem tampered_bytes_rejected_by_integrity :
    resolveBag cyclicIntegrity (some .strict) tamperedStore cyclicBag =
      .error (.digestMismatch pingId pingCid) := by
  have hobj : Wire.IsObjectCid pingCid := rfl
  have hst : tamperedStore pingCid = some pongBytes := by simp [tamperedStore, storeOfList]
  have hchk : cyclicIntegrity.check pingCid pongBytes = false := by decide +kernel
  have h1 : resolveMember cyclicIntegrity (some .strict) tamperedStore
      ⟨pingId, sysvVoidToI32Pure, pingCid⟩ = .error (.digestMismatch pingId pingCid) := by
    unfold resolveMember
    simp [hobj, hst, hchk]
  exact resolveBag_eq_error_of_members cyclicBag_wf (by simp [cyclicBag, resolveMembers, h1])

/-- Duplicate CID / logical ID mismatch: `pingCid` resolves to `pongObj` (whose `id` is `pongId`,
not `pingId`) -> fails with `.idMismatch` even under `.decodeOnly`! -/
theorem id_mismatch_rejected :
    resolveBag .decodeOnly (some .strict) tamperedStore cyclicBag =
      .error (.idMismatch pingId pongId pingCid) := by
  have hwf : pongObj.check = true := by decide +kernel
  have hne : pongObj.id ≠ pingId := by decide
  have h1 : resolveMember .decodeOnly (some .strict) tamperedStore
      ⟨pingId, sysvVoidToI32Pure, pingCid⟩ = .error (.idMismatch pingId pongId pingCid) := by
    simp [resolveMember, tamperedStore, storeOfList, IntegrityPolicy.check, pongBytes_pair.2,
      functionObj_dasl_roundtrip, hwf, hne, Wire.IsObjectCid, pingCid, objCid, mkObjectCid,
      objectCidBytesOfDigest]
    rfl
  exact resolveBag_eq_error_of_members cyclicBag_wf (by simp [cyclicBag, resolveMembers, h1])

/-- ABI/interface mismatch: manifest declares `sysvPtrToI32ReadOnly` for `pingId`,
but stored `pingObj` has `sysvVoidToI32Pure` -> fails with `.interfaceMismatch`. -/
def wrongInterfaceBag : BagManifest :=
  { cyclicBag with
    members :=
      [⟨pingId, sysvPtrToI32ReadOnly, pingCid⟩,
       ⟨pongId, sysvVoidToI32Pure, pongCid⟩]
    exports := [⟨"ping", pingId, none, "ping", sysvPtrToI32ReadOnly⟩] }

theorem wrongInterfaceBag_wf : wrongInterfaceBag.WF := by decide +kernel

theorem interface_mismatch_rejected :
    resolveBag .decodeOnly (some .strict) cyclicStore wrongInterfaceBag =
      .error (.interfaceMismatch pingId pingCid) := by
  have hwf : pingObj.check = true := by decide +kernel
  have hid : pingObj.id = pingId := rfl
  have htyNe : pingObj.funcType ≠ sysvPtrToI32ReadOnly := by decide
  have h1 : resolveMember .decodeOnly (some .strict) cyclicStore
      ⟨pingId, sysvPtrToI32ReadOnly, pingCid⟩ = .error (.interfaceMismatch pingId pingCid) := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid pingCid := rfl
    have hst : cyclicStore pingCid = some pingBytes := by simp [cyclicStore, storeOfList]
    simp [hobj, hst, IntegrityPolicy.check, pingBytes_pair.2, functionObj_dasl_roundtrip, hwf,
      hid, htyNe]
  exact resolveBag_eq_error_of_members wrongInterfaceBag_wf
    (by simp [wrongInterfaceBag, resolveMembers, h1])

/-- Opaque IR inside a resolved function object fails under `.strict` IR policy
with `.irValidationFailed`, and succeeds under `.allowOpaque`. -/
def opaqueFnObj : FunctionObj where
  id := pingId
  funcType := sysvPtrToVoidReadWrite
  provenance := none
  impl := .ir sampleOpaqueEnv
  claims := []
  annotations := []

def opaqueFnBytes : ByteArray := canonicalBytes opaqueFnObj.toDasl

theorem opaqueFnBytes_pair :
    opaqueFnObj.wireEncode? = some opaqueFnBytes ∧
      Wire.parse? opaqueFnBytes = some opaqueFnObj.toDasl := by
  have hlinks : Drisl.links (Wire.toOrdered opaqueFnObj.toDasl) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered opaqueFnObj.toDasl), Wire.ValidLink l := by
    simp [hlinks]
  have hbound : (Wire.canonicalModel opaqueFnObj.toDasl).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact wire_canonical_pair _ hvalid hbound rfl

def opaqueBag : BagManifest where
  bagName := "opaque-ir-bag"
  provenance := none
  members := [⟨pingId, sysvPtrToVoidReadWrite, pingCid⟩]
  wires := []
  imports := []
  exports := []
  residual := []
  annotations := []

theorem opaqueBag_wf : opaqueBag.WF := by decide +kernel

def opaqueStore : ByteStore := storeOfList [(pingCid, opaqueFnBytes)]

theorem opaque_ir_rejected_in_strict_bag :
    resolveBag .decodeOnly (some .strict) opaqueStore opaqueBag =
      .error (.irValidationFailed pingId .opaqueRejected) := by
  have hwf : opaqueFnObj.check = true := by decide +kernel
  have h1 : resolveMember .decodeOnly (some .strict) opaqueStore
      ⟨pingId, sysvPtrToVoidReadWrite, pingCid⟩ =
      .error (.irValidationFailed pingId .opaqueRejected) := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid pingCid := rfl
    have hst : opaqueStore pingCid = some opaqueFnBytes := by simp [opaqueStore, storeOfList]
    have hid : opaqueFnObj.id = pingId := rfl
    have hty : opaqueFnObj.funcType = sysvPtrToVoidReadWrite := rfl
    have henv : opaqueFnObj.impl.envelope? = some sampleOpaqueEnv := rfl
    simp [hobj, hst, IntegrityPolicy.check, opaqueFnBytes_pair.2, functionObj_dasl_roundtrip,
      hwf, hid, hty, henv, opaque_rejected_strict]
  exact resolveBag_eq_error_of_members opaqueBag_wf (by simp [opaqueBag, resolveMembers, h1])

theorem opaque_ir_accepted_in_allowOpaque_bag :
    ∃ rb, resolveBag .decodeOnly (some .allowOpaque) opaqueStore opaqueBag = .ok rb ∧
      rb.lookup pingId = some opaqueFnObj := by
  have hwf : opaqueFnObj.check = true := by decide +kernel
  have h1 : resolveMember .decodeOnly (some .allowOpaque) opaqueStore
      ⟨pingId, sysvPtrToVoidReadWrite, pingCid⟩ = .ok opaqueFnObj := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid pingCid := rfl
    have hst : opaqueStore pingCid = some opaqueFnBytes := by simp [opaqueStore, storeOfList]
    have hid : opaqueFnObj.id = pingId := rfl
    have hty : opaqueFnObj.funcType = sysvPtrToVoidReadWrite := rfl
    have henv : opaqueFnObj.impl.envelope? = some sampleOpaqueEnv := rfl
    simp [hobj, hst, IntegrityPolicy.check, opaqueFnBytes_pair.2, functionObj_dasl_roundtrip,
      hwf, hid, hty, henv, opaque_accepted_allowOpaque]
  have hres : resolveMembers .decodeOnly (some .allowOpaque) opaqueStore opaqueBag.members =
      .ok [(⟨pingId, sysvPtrToVoidReadWrite, pingCid⟩, opaqueFnObj)] := by
    simp [opaqueBag, resolveMembers, h1]
  exact ⟨⟨opaqueBag_wf, _, resolveMembers_map_fst hres⟩,
    resolveBag_eq_ok_of_members opaqueBag_wf hres, by simp [ResolvedBag.lookup]⟩

/-- Invalid manifest cases: duplicate member IDs, wire to missing member, export type
disagreeing with member declaredType all fail `BagManifest.WF` and `resolveBag`. -/
def dupMemberBag : BagManifest :=
  { cyclicBag with
    members := [⟨pingId, sysvVoidToI32Pure, pingCid⟩, ⟨pingId, sysvVoidToI32Pure, pingCid⟩] }

def missingWireTargetBag : BagManifest :=
  { cyclicBag with wires := [⟨pingId, 0, ⟨9, 9⟩, .call⟩] }

def badExportTypeBag : BagManifest :=
  { cyclicBag with exports := [⟨"ping", pingId, none, "ping", sysvPtrToI32ReadOnly⟩] }

theorem dupMemberBag_rejected :
    resolveBag .decodeOnly none cyclicStore dupMemberBag = .error .invalidManifest := by
  have hbad : ¬ dupMemberBag.WF := by decide +kernel
  simp [resolveBag, hbad]

theorem missingWireTargetBag_rejected :
    resolveBag .decodeOnly none cyclicStore missingWireTargetBag = .error .invalidManifest := by
  have hbad : ¬ missingWireTargetBag.WF := by decide +kernel
  simp [resolveBag, hbad]

theorem badExportTypeBag_rejected :
    resolveBag .decodeOnly none cyclicStore badExportTypeBag = .error .invalidManifest := by
  have hbad : ¬ badExportTypeBag.WF := by decide +kernel
  simp [resolveBag, hbad]

end Silmaril.Formats.Dasl.FunctionBag.Examples
