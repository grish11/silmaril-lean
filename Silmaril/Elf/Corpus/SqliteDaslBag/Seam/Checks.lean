module

public import Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Thms
public import Silmaril.Elf.Corpus.SqliteDaslBag.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteDaslBag.Basic

/-! # Positive replays and fail-closed negative checks for the DASL-bag-to-execution seam

Exercises:
1. Full end-to-end positive wire replays on pinned SQLite 3.54.1
   `julianDayCallBagWire` (`computeYMD -> validJulianDay`) and
   `ogLeafPairBagWire` (`sqlite3_threadsafe` + `sqlite3Get4byte`).
2. Fail-closed negative checks showing rejection on wrong body bytes (even with
   forged `ClaimRef` strings), wrong ABI/binding, opaque body smuggling,
   unexpected relocations, mismatched IR, unresolved `datetimeError` import
   dropped or closed as a wire, cross-bag proof mismatch, and tampered SHA-256
   store bytes.
-/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Checks

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Formats.Dasl.FunctionBag.Sha256
open Silmaril.Elf.Corpus
open Silmaril.Elf.Corpus.SqliteDaslBag
open Silmaril.Elf.Corpus.SqliteDaslBag.Seam
open Silmaril.Elf.Link
open Silmaril.Machine.Execution (Reaches)
open Silmaril.Process (Memory)
open Silmaril.Process.CLI
open Silmaril.Semantics.FunctionBag
open Silmaril.X86
open Silmaril.X86.Link (Blob)

/-! ### 1. Positive end-to-end wire replays -/

theorem julianDay_cut_wire_replay :
    ∃ witness, checkJulianDayCutWire julianDayCallBagWire julianDayStore = .ok witness ∧
      witness.manifest = julianDayCallBag ∧
      witness.calleeCfg = validJulianDayCfg := by
  obtain ⟨rb, hres, hrbLookV, hrbLookC⟩ := julianDayCallBag_resolves_allowOpaque
  have hdr := decodeAndResolveSha256_eq_ok julianDayCallBag_wire_roundtrip julianDayCallBag_wf hres
  have hcal : checkStrictPairedMember validJulianDaySpec rb =
      .ok ⟨⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
        validJulianDayObj, validJulianDayIrEnv, .scalarCfg validJulianDayCfg⟩ :=
    checkStrictPairedMember_eq_ok rfl hrbLookV rfl rfl
      Proofs.Elf.Corpus.SqliteDaslBag.validJulianDayIr_strict_ok
  have hclr : checkOpaqueCaller computeYMDId computeYMDObj.funcType rb =
      .ok ⟨⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩,
        computeYMDObj, computeYMDOpaque⟩ :=
    checkOpaqueCaller_eq_ok rfl hrbLookC rfl rfl
      Proofs.Elf.Corpus.SqliteDaslBag.computeYMDIr_allowOpaque_ok
  have hwires : julianDayCallBag.wires = [expectedJulianDayWire] := rfl
  have himp : checkOpenImport "computeYMD+0x12b:datetimeError" computeYMDId 0x12b
      (some datetimeErrorId) "datetimeError" sysvPtrToVoidReadWrite .tail julianDayCallBag =
      .ok ⟨"computeYMD+0x12b:datetimeError", computeYMDId, 0x12b, some datetimeErrorId,
        "datetimeError", sysvPtrToVoidReadWrite, .tail⟩ := rfl
  have hexp : checkAmbientExport "validJulianDay" validJulianDayId "validJulianDay"
      validJulianDayObj.funcType julianDayCallBag =
      .ok ⟨"validJulianDay", validJulianDayId, none, "validJulianDay",
        validJulianDayObj.funcType⟩ := rfl
  refine ⟨⟨julianDayCallBag, rb,
    ⟨⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
      validJulianDayObj, validJulianDayIrEnv, .scalarCfg validJulianDayCfg⟩,
    validJulianDayCfg,
    ⟨⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj, computeYMDOpaque⟩,
    ⟨"computeYMD+0x12b:datetimeError", computeYMDId, 0x12b, some datetimeErrorId,
      "datetimeError", sysvPtrToVoidReadWrite, .tail⟩,
    ⟨"validJulianDay", validJulianDayId, none, "validJulianDay", validJulianDayObj.funcType⟩⟩,
    ?_, rfl, rfl⟩
  rw [checkJulianDayCutWire_eq_of_ok hdr]
  unfold checkJulianDayCutBag
  rw [hcal, hclr, hwires]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [himp, hexp]

/-- Closed end-to-end replay on pinned `julianDayCallBagWire` + `julianDayStore`:
connects the canonical DRISL wire bytes and SHA-256 store directly to the
linked native x86 + register-IR run, confined 8-byte stack write, and
resolved DASL `ScalarCfg` return value. -/
theorem julianDay_cut_end_to_end {raw : Silmaril.Formats.ELF.Bytes} {pre : MState}
    (bound : SqliteJulianDay.Bag.Call.Bound raw)
    (ready : SqliteJulianDay.Bag.Call.Ready raw pre)
    (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let slot := SqliteJulianDay.Bag.Call.stackSlot pre
    let w := SqliteJulianDay.Bag.Call.link slot tailEffects
    let trace := [SqliteJulianDay.Bag.Call.store slot, SqliteJulianDay.Bag.Call.load slot]
    ∃ final,
      Run (Step.Within w.flatten (w.wiredStep (SqliteJulianDay.Bag.Call.assemblyStep raw slot)))
        SqliteJulianDay.Bag.Call.caller pre trace none final ∧
      Run (Step.Within w.flatten (w.wiredStep (SqliteJulianDay.Bag.Call.irStep raw slot)))
        SqliteJulianDay.Bag.Call.caller pre trace none final ∧
      final.core.rip = SqliteJulianDay.Bag.Call.continuation ∧
      final.core.read .rsp = pre.core.read .rsp ∧
      Memory.WritesOnly pre.memory final.memory slot 8 ∧
      validJulianDayCfg.evalPure 4 [.v64 (pre.core.read .rdi)] =
        some (some (.v32 ((final.core.read .rax).setWidth 32))) := by
  obtain ⟨witness, hchk, _, hcfg⟩ := julianDay_cut_wire_replay
  have hsound := julianDay_dasl_cut_exec_sound hchk bound ready tailEffects
  obtain ⟨_, _, _, _, _, _, _, _, _, final, h1, h2, h3, h4, h5, h6⟩ := hsound
  rw [hcfg] at h6
  exact ⟨final, h1, h2, h3, h4, h5, h6⟩

theorem ogLeafPair_wire_replay :
    ∃ witness, checkOgLeafPairWire ogLeafPairBagWire ogLeafPairStore = .ok witness ∧
      witness.manifest = ogLeafPairBag ∧
      witness.threadsafePureLeaf = .literal 1#32 ∧
      witness.get4BufferIr = BufferLeaf.IR.recipe .get4 := by
  obtain ⟨rb, hres, hlookG4, hlookTS⟩ := ogLeafPairBag_resolves_strict
  have hdr := decodeAndResolveSha256_eq_ok ogLeafPairBag_wire_roundtrip ogLeafPairBag_wf hres
  have hts : checkStrictPairedMember threadsafeSpec rb =
      .ok ⟨⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩,
        threadsafeObj, threadsafeIrEnv, .scalarExpr threadsafeExpr⟩ :=
    checkStrictPairedMember_eq_ok rfl hlookTS rfl rfl
      Proofs.Elf.Corpus.SqliteDaslBag.threadsafeIr_strict_ok
  have hg4 : checkStrictPairedMember get4Spec rb =
      .ok ⟨⟨get4Id, get4Obj.funcType, get4Cid⟩,
        get4Obj, get4IrEnv, .scalarExpr get4Expr⟩ :=
    checkStrictPairedMember_eq_ok rfl hlookG4 rfl rfl
      Proofs.Elf.Corpus.SqliteDaslBag.get4Ir_strict_ok
  have hwires : ogLeafPairBag.wires.isEmpty = true := rfl
  have htsExp : checkAmbientExport "sqlite3_threadsafe" threadsafeId "sqlite3_threadsafe"
      threadsafeObj.funcType ogLeafPairBag =
      .ok ⟨"sqlite3_threadsafe", threadsafeId, none, "sqlite3_threadsafe",
        threadsafeObj.funcType⟩ := rfl
  have hg4Exp : checkAmbientExport "sqlite3Get4byte" get4Id "sqlite3Get4byte"
      get4Obj.funcType ogLeafPairBag =
      .ok ⟨"sqlite3Get4byte", get4Id, none, "sqlite3Get4byte", get4Obj.funcType⟩ := rfl
  refine ⟨⟨ogLeafPairBag, rb,
    ⟨⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩,
      threadsafeObj, threadsafeIrEnv, .scalarExpr threadsafeExpr⟩,
    .literal 1#32,
    ⟨⟨get4Id, get4Obj.funcType, get4Cid⟩,
      get4Obj, get4IrEnv, .scalarExpr get4Expr⟩,
    BufferLeaf.IR.recipe .get4,
    ⟨"sqlite3_threadsafe", threadsafeId, none, "sqlite3_threadsafe", threadsafeObj.funcType⟩,
    ⟨"sqlite3Get4byte", get4Id, none, "sqlite3Get4byte", get4Obj.funcType⟩⟩,
    ?_, rfl, rfl, rfl⟩
  rw [checkOgLeafPairWire_eq_of_ok hdr]
  unfold checkOgLeafPairBag
  rw [hts, hg4, hwires]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [htsExp, hg4Exp]
  simp only [threadsafe_ir_projects_to_pureLeaf.1, get4_ir_projects_to_bufferLeaf.1]

/-- Closed strict end-to-end replay on pinned `ogLeafPairBagWire` + `ogLeafPairStore`
directly from `Dyn.ExeLoaded`. -/
theorem ogLeafPair_end_to_end {fs : List Blob} {bs : List Word}
    {ifn : Word → Option Word} {res : Word} {m : MState}
    (loaded : Dyn.ExeLoaded (SqliteBufferLeaves.Og.file :: fs) (0#64 :: bs) ifn false res m.memory) :
    (∀ exit : Word,
      m.core.rip = BitVec.ofNat 64 SqliteTranslationRecord.threadsafeDecl.extent.va.toNat →
      PureLeaf.CallReady m exit →
      ∃ final,
        PureLeaf.FirstReturn exit (m.core.read .rsp).toNat 1 m final ∧
        Reaches Open9.step m final ∧
        final.core.rip = exit ∧
        final.memory = m.memory ∧
        (∀ xs, (final.core.read .rax).setWidth 32 = (PureLeaf.Canonical.Expr.literal 1#32).eval xs)) ∧
    (∀ exit : Word,
      BufferLeaf.Entry m (0#64 + BitVec.ofNat 64 SqliteBufferLeaves.Og.get4.address) exit →
      BufferLeaf.Effect .get4 (0#64 + BitVec.ofNat 64 SqliteBufferLeaves.Og.get4.address)
        SqliteBufferLeaves.Og.get4.code m exit ∧
      BufferLeaf.IR.Implements (BufferLeaf.IR.recipe .get4) .get4) := by
  obtain ⟨witness, hchk, _, hpl, hbuf⟩ := ogLeafPair_wire_replay
  have hsound := ogLeafPair_dasl_exeLoaded_sound hchk loaded
  obtain ⟨_, _, _, _, _, htsRun, hg4Run⟩ := hsound
  refine ⟨?_, ?_⟩
  · intro exit hrip hcall
    obtain ⟨final, hfr, ho9, hfrip, hmem, hrax, _⟩ := htsRun exit hrip hcall
    rw [hpl] at hrax
    exact ⟨final, hfr, ho9, hfrip, hmem, hrax⟩
  · intro exit hentry
    have ⟨heff, himp⟩ := hg4Run exit hentry
    rw [hbuf] at himp
    exact ⟨heff, himp⟩

/-! ### 2. Fail-closed negative tests (relevant semantic, ABI, import, opaque & digest substitutions) -/

/-- Helper constructing a `ResolvedBag` directly for mutated-bag fail-closed tests. -/
def mkResolved {m : BagManifest} (hwf : m.WF) (entries : List (MemberEntry × FunctionObj))
    (hcov : entries.map Prod.fst = m.members) : ResolvedBag m :=
  ⟨hwf, entries, hcov⟩

/-- N1a: Wrong machine code bytes in `sqlite3_threadsafe` (`mov eax, 2; ret` instead of `1`),
even while retaining the original `ClaimRef` string (`og_threadsafe_of_exeLoaded`) and
original strict IR -> FAILS CLOSED with `.wrongBodyBytes threadsafeId`. -/
def wrongBytesThreadsafeObj : FunctionObj :=
  { threadsafeObj with
    impl := .paired .x86_64 ⟨#[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]⟩ false threadsafeIrEnv }

theorem wrong_bytes_threadsafe_fails_closed :
    checkOgLeafPairBag
      (mkResolved ogLeafPairBag_wf
        [(⟨get4Id, get4Obj.funcType, get4Cid⟩, get4Obj),
         (⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩, wrongBytesThreadsafeObj)]
        rfl) =
      .error (.wrongBodyBytes threadsafeId) := by
  have hfind : ogLeafPairBag.findMember? threadsafeId =
      some ⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩ := rfl
  have hlook : (mkResolved ogLeafPairBag_wf
        [(⟨get4Id, get4Obj.funcType, get4Cid⟩, get4Obj),
         (⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩, wrongBytesThreadsafeObj)]
        rfl).lookup threadsafeId = some wrongBytesThreadsafeObj := rfl
  have hty : wrongBytesThreadsafeObj.funcType = threadsafeSpec.expectedType := rfl
  have himpl : wrongBytesThreadsafeObj.impl =
      .paired .x86_64 ⟨#[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]⟩ false threadsafeIrEnv := rfl
  have hbytesNe : (⟨#[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]⟩ : ByteArray) ≠
      threadsafeSpec.expectedBytes := by decide +kernel
  have hmem : checkStrictPairedMember threadsafeSpec
      (mkResolved ogLeafPairBag_wf
        [(⟨get4Id, get4Obj.funcType, get4Cid⟩, get4Obj),
         (⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩, wrongBytesThreadsafeObj)]
        rfl) = .error (.wrongBodyBytes threadsafeId) := by
    unfold checkStrictPairedMember
    rw [show threadsafeSpec.id = threadsafeId from rfl, hfind, hlook]
    dsimp only
    rw [hty, himpl]
    simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, hbytesNe]
  unfold checkOgLeafPairBag
  rw [hmem]

/-- N1b: Wrong machine code bytes in `validJulianDay` (mutated byte while retaining
the original `ClaimRef` string `"first_return"` and original CFG) ->
FAILS CLOSED with `.wrongBodyBytes validJulianDayId`. -/
def wrongBytesValidJulianDayObj : FunctionObj :=
  { validJulianDayObj with
    impl := .paired .x86_64 ⟨#[0x31, 0xc0, 0xc3]⟩ false validJulianDayIrEnv }

theorem wrong_bytes_validJulianDay_fails_closed :
    checkJulianDayCutBag
      (mkResolved julianDayCallBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
            wrongBytesValidJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) =
      .error (.wrongBodyBytes validJulianDayId) := by
  have hfind : julianDayCallBag.findMember? validJulianDayId =
      some ⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩ := rfl
  have hlook : (mkResolved julianDayCallBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
            wrongBytesValidJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl).lookup validJulianDayId = some wrongBytesValidJulianDayObj := rfl
  have hty : wrongBytesValidJulianDayObj.funcType = validJulianDaySpec.expectedType := rfl
  have himpl : wrongBytesValidJulianDayObj.impl =
      .paired .x86_64 ⟨#[0x31, 0xc0, 0xc3]⟩ false validJulianDayIrEnv := rfl
  have hbytesNe : (⟨#[0x31, 0xc0, 0xc3]⟩ : ByteArray) ≠ validJulianDaySpec.expectedBytes := by
    decide +kernel
  have hmem : checkStrictPairedMember validJulianDaySpec
      (mkResolved julianDayCallBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
            wrongBytesValidJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) = .error (.wrongBodyBytes validJulianDayId) := by
    unfold checkStrictPairedMember
    rw [show validJulianDaySpec.id = validJulianDayId from rfl, hfind, hlook]
    dsimp only
    rw [hty, himpl]
    simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, hbytesNe]
  unfold checkJulianDayCutBag
  rw [hmem]

/-- N2: Wrong ABI / memory effect on `validJulianDay` (`memoryEffect := .readWrite`
instead of `.none`, declared consistently in both manifest and function object) ->
FAILS CLOSED with `.wrongAbi validJulianDayId`. -/
def wrongAbiType : FuncType :=
  { validJulianDayObj.funcType with
    abi := { validJulianDayObj.funcType.abi with memoryEffect := .readWrite } }

def wrongAbiValidJulianDayObj : FunctionObj :=
  { validJulianDayObj with funcType := wrongAbiType }

def wrongAbiBag : BagManifest :=
  { julianDayCallBag with
    members :=
      [⟨validJulianDayId, wrongAbiType, validJulianDayCid⟩,
       ⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩]
    exports :=
      [⟨"validJulianDay", validJulianDayId, none, "validJulianDay", wrongAbiType⟩] }

theorem wrongAbiBag_wf : wrongAbiBag.WF := by
  unfold BagManifest.WF
  refine ⟨by decide, trivial, by decide, ?_, by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide⟩
  · intro entry hentry
    simp only [wrongAbiBag, List.mem_cons, List.not_mem_nil, or_false] at hentry
    rcases hentry with rfl | rfl
    · exact ⟨by decide +kernel, rfl⟩
    · exact ⟨by decide +kernel, rfl⟩
  · intro i hi
    simp only [wrongAbiBag, julianDayCallBag, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact ⟨by decide, by decide, by decide +kernel⟩
  · intro e he
    simp only [wrongAbiBag, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨by decide, by decide, by decide +kernel, _, List.mem_cons_self, rfl, rfl⟩
  · intro r hr
    simp only [wrongAbiBag, julianDayCallBag, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact ⟨by decide, trivial⟩

theorem wrong_abi_validJulianDay_fails_closed :
    checkJulianDayCutBag
      (mkResolved wrongAbiBag_wf
        [(⟨validJulianDayId, wrongAbiType, validJulianDayCid⟩, wrongAbiValidJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) =
      .error (.wrongAbi validJulianDayId) := by
  have hfind : wrongAbiBag.findMember? validJulianDayId =
      some ⟨validJulianDayId, wrongAbiType, validJulianDayCid⟩ := rfl
  have hlook : (mkResolved wrongAbiBag_wf
        [(⟨validJulianDayId, wrongAbiType, validJulianDayCid⟩, wrongAbiValidJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl).lookup validJulianDayId = some wrongAbiValidJulianDayObj := rfl
  have htyNe : wrongAbiValidJulianDayObj.funcType ≠ validJulianDaySpec.expectedType := by decide
  have hmem : checkStrictPairedMember validJulianDaySpec
      (mkResolved wrongAbiBag_wf
        [(⟨validJulianDayId, wrongAbiType, validJulianDayCid⟩, wrongAbiValidJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) = .error (.wrongAbi validJulianDayId) := by
    unfold checkStrictPairedMember
    rw [show validJulianDaySpec.id = validJulianDayId from rfl, hfind, hlook]
    dsimp only
    exact ite_eq_left_iff.mpr fun h => absurd htyNe h
  unfold checkJulianDayCutBag
  rw [hmem]

/-- N3: Opaque body smuggling: replacing behavioral callee `validJulianDay` with
an explicit `silmaril/ir/opaque/v1` body (still carrying `"first_return"` in `claims`)
-> FAILS CLOSED with `.opaqueBodyNotAdmitted validJulianDayId`. Opaque bodies are
NEVER admitted as behavioral evidence. -/
def opaqueSmuggledCalleeObj : FunctionObj :=
  { validJulianDayObj with
    impl := .ir (opaqueDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ []
      ⟨"claimed opaque replacement", "x86-64/et-rel"⟩) }

theorem opaque_smuggled_callee_fails_closed :
    checkJulianDayCutBag
      (mkResolved julianDayCallBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
            opaqueSmuggledCalleeObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) =
      .error (.opaqueBodyNotAdmitted validJulianDayId) := by
  have hfind : julianDayCallBag.findMember? validJulianDayId =
      some ⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩ := rfl
  have hlook : (mkResolved julianDayCallBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
            opaqueSmuggledCalleeObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl).lookup validJulianDayId = some opaqueSmuggledCalleeObj := rfl
  have hty : opaqueSmuggledCalleeObj.funcType = validJulianDaySpec.expectedType := rfl
  have himpl : opaqueSmuggledCalleeObj.impl =
      .ir (opaqueDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ []
        ⟨"claimed opaque replacement", "x86-64/et-rel"⟩) := rfl
  have hmem : checkStrictPairedMember validJulianDaySpec
      (mkResolved julianDayCallBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
            opaqueSmuggledCalleeObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) = .error (.opaqueBodyNotAdmitted validJulianDayId) := by
    unfold checkStrictPairedMember
    rw [show validJulianDaySpec.id = validJulianDayId from rfl, hfind, hlook]
    dsimp only
    rw [hty, himpl]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  unfold checkJulianDayCutBag
  rw [hmem]

/-- N4: Relocations present (`hasRelocations = true`) on a relocation-free leaf ->
FAILS CLOSED with `.relocationsPresent validJulianDayId`. -/
def relocValidJulianDayObj : FunctionObj :=
  { validJulianDayObj with
    impl := .paired .x86_64 (bytesOfX86 SqliteJulianDay.object.body) true validJulianDayIrEnv }

theorem relocations_present_fails_closed :
    checkJulianDayCutBag
      (mkResolved julianDayCallBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
            relocValidJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) =
      .error (.relocationsPresent validJulianDayId) := by
  have hfind : julianDayCallBag.findMember? validJulianDayId =
      some ⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩ := rfl
  have hlook : (mkResolved julianDayCallBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
            relocValidJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl).lookup validJulianDayId = some relocValidJulianDayObj := rfl
  have hty : relocValidJulianDayObj.funcType = validJulianDaySpec.expectedType := rfl
  have himpl : relocValidJulianDayObj.impl =
      .paired .x86_64 (bytesOfX86 SqliteJulianDay.object.body) true validJulianDayIrEnv := rfl
  have hmem : checkStrictPairedMember validJulianDaySpec
      (mkResolved julianDayCallBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
            relocValidJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) = .error (.relocationsPresent validJulianDayId) := by
    unfold checkStrictPairedMember
    rw [show validJulianDaySpec.id = validJulianDayId from rfl, hfind, hlook]
    dsimp only
    rw [hty, himpl]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  unfold checkJulianDayCutBag
  rw [hmem]

/-- N5: Mismatched strict IR body (`constI32 2` instead of `constI32 1` on
`sqlite3_threadsafe`, even with exact x86 bytes and `ClaimRef` unchanged) ->
FAILS CLOSED with `.irMismatch threadsafeId`. -/
def wrongIrThreadsafeEnv : IrEnvelope :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ [pureNoMemExt] (.constI32 2)

def wrongIrThreadsafeObj : FunctionObj :=
  { threadsafeObj with
    impl := .paired .x86_64 (bytesOfX86 SqliteAssembly.returnOne.bytes) false wrongIrThreadsafeEnv }

theorem wrong_ir_threadsafe_fails_closed :
    checkOgLeafPairBag
      (mkResolved ogLeafPairBag_wf
        [(⟨get4Id, get4Obj.funcType, get4Cid⟩, get4Obj),
         (⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩, wrongIrThreadsafeObj)]
        rfl) =
      .error (.irMismatch threadsafeId) := by
  have hfind : ogLeafPairBag.findMember? threadsafeId =
      some ⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩ := rfl
  have hlook : (mkResolved ogLeafPairBag_wf
        [(⟨get4Id, get4Obj.funcType, get4Cid⟩, get4Obj),
         (⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩, wrongIrThreadsafeObj)]
        rfl).lookup threadsafeId = some wrongIrThreadsafeObj := rfl
  have hty : wrongIrThreadsafeObj.funcType = threadsafeSpec.expectedType := rfl
  have himpl : wrongIrThreadsafeObj.impl =
      .paired .x86_64 threadsafeSpec.expectedBytes false wrongIrThreadsafeEnv := rfl
  have hdec : decodeIr .strict wrongIrThreadsafeEnv = .ok (.scalarExpr (.constI32 2)) := rfl
  have hirNe : DecodedIr.scalarExpr (.constI32 2) ≠ threadsafeSpec.expectedIr := by decide
  have hmem : checkStrictPairedMember threadsafeSpec
      (mkResolved ogLeafPairBag_wf
        [(⟨get4Id, get4Obj.funcType, get4Cid⟩, get4Obj),
         (⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩, wrongIrThreadsafeObj)]
        rfl) = .error (.irMismatch threadsafeId) := by
    unfold checkStrictPairedMember
    rw [show threadsafeSpec.id = threadsafeId from rfl, hfind, hlook]
    dsimp only
    rw [hty, himpl]
    simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, hdec, hirNe]
  unfold checkOgLeafPairBag
  rw [hmem]

/-- N6a: Unresolved import `datetimeError` dropped (wrongly treated as absent/closed) ->
FAILS CLOSED with `.missingOpenImport "computeYMD+0x12b:datetimeError"`. -/
def droppedImportBag : BagManifest :=
  { julianDayCallBag with imports := [] }

theorem droppedImportBag_wf : droppedImportBag.WF := by
  unfold BagManifest.WF
  refine ⟨by decide, trivial, by decide, ?_, by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · intro entry hentry
    simp only [droppedImportBag, julianDayCallBag, List.mem_cons, List.not_mem_nil, or_false] at hentry
    rcases hentry with rfl | rfl
    · exact ⟨by decide +kernel, rfl⟩
    · exact ⟨by decide +kernel, rfl⟩
  · intro e he
    simp only [droppedImportBag, julianDayCallBag, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨by decide, by decide, by decide +kernel, _, List.mem_cons_self, rfl, rfl⟩
  · intro r hr
    simp only [droppedImportBag, julianDayCallBag, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact ⟨by decide, trivial⟩

theorem dropped_datetimeError_import_fails_closed :
    checkJulianDayCutBag
      (mkResolved droppedImportBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩, validJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) =
      .error (.missingOpenImport "computeYMD+0x12b:datetimeError") := by
  have hcal : checkStrictPairedMember validJulianDaySpec
      (mkResolved droppedImportBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩, validJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) =
      .ok ⟨⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
        validJulianDayObj, validJulianDayIrEnv, .scalarCfg validJulianDayCfg⟩ :=
    checkStrictPairedMember_eq_ok rfl rfl rfl rfl
      Proofs.Elf.Corpus.SqliteDaslBag.validJulianDayIr_strict_ok
  have hclr : checkOpaqueCaller computeYMDId computeYMDObj.funcType
      (mkResolved droppedImportBag_wf
        [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩, validJulianDayObj),
         (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)]
        rfl) =
      .ok ⟨⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩,
        computeYMDObj, computeYMDOpaque⟩ :=
    checkOpaqueCaller_eq_ok rfl rfl rfl rfl
      Proofs.Elf.Corpus.SqliteDaslBag.computeYMDIr_allowOpaque_ok
  have hwires : droppedImportBag.wires = [expectedJulianDayWire] := rfl
  have himp : checkOpenImport "computeYMD+0x12b:datetimeError" computeYMDId 0x12b
      (some datetimeErrorId) "datetimeError" sysvPtrToVoidReadWrite .tail droppedImportBag =
      .error (.missingOpenImport "computeYMD+0x12b:datetimeError") := rfl
  unfold checkJulianDayCutBag
  rw [hcal, hclr, hwires]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [himp]

/-- N6b: Unresolved `datetimeError` site (`0x12b`) falsely closed by an extra internal wire ->
FAILS CLOSED at `checkOpenImport` (`.openImportClosedAsWire`). -/
def closedAsWireBag : BagManifest :=
  { julianDayCallBag with
    wires := [expectedJulianDayWire, ⟨computeYMDId, 0x12b, validJulianDayId, .tail⟩] }

theorem closed_datetimeError_wire_rejected_by_openImport :
    checkOpenImport "computeYMD+0x12b:datetimeError" computeYMDId 0x12b (some datetimeErrorId)
      "datetimeError" sysvPtrToVoidReadWrite .tail closedAsWireBag =
      .error (.openImportClosedAsWire "computeYMD+0x12b:datetimeError") := rfl

/-- N7: Cross-bag mismatch: applying `checkJulianDayCutBag` to the resolved
`ogLeafPairBag` fails closed (and vice versa). -/
theorem cross_bag_og_into_julianDay_fails_closed :
    ∃ rb, resolveBag integrityPolicy (some .strict) ogLeafPairStore ogLeafPairBag = .ok rb ∧
      checkJulianDayCutBag rb = .error (.missingMember validJulianDayId) := by
  obtain ⟨rb, hres, _, _⟩ := ogLeafPairBag_resolves_strict
  refine ⟨rb, hres, ?_⟩
  have hfind : ogLeafPairBag.findMember? validJulianDayId = none := rfl
  unfold checkJulianDayCutBag checkStrictPairedMember
  rw [show validJulianDaySpec.id = validJulianDayId from rfl, hfind]

theorem cross_bag_julianDay_into_og_fails_closed :
    ∃ rb, resolveBag integrityPolicy (some .allowOpaque) julianDayStore julianDayCallBag = .ok rb ∧
      checkOgLeafPairBag rb = .error (.missingMember threadsafeId) := by
  obtain ⟨rb, hres, _, _⟩ := julianDayCallBag_resolves_allowOpaque
  refine ⟨rb, hres, ?_⟩
  have hfind : julianDayCallBag.findMember? threadsafeId = none := rfl
  unfold checkOgLeafPairBag checkStrictPairedMember
  rw [show threadsafeSpec.id = threadsafeId from rfl, hfind]

/-- N8: Mandatory SHA-256 CID integrity check (never silently `.decodeOnly`):
swapping stored bytes at `validJulianDayCid` fails closed with `.digestMismatch`. -/
def tamperedJulianStore : ByteStore :=
  storeOfList [(validJulianDayCid, computeYMDWire), (computeYMDCid, computeYMDWire)]

theorem tampered_sha256_store_fails_closed :
    checkJulianDayCutWire julianDayCallBagWire tamperedJulianStore =
      .error (.resolveFailed (.digestMismatch validJulianDayId validJulianDayCid)) := by
  have hchk : integrityPolicy.check validJulianDayCid computeYMDWire = false := by
    change (validJulianDayCid == computeYMDCid) = false
    exact Proofs.Elf.Corpus.SqliteDaslBag.julianDay_cids_distinct
  have h1 : resolveMember integrityPolicy (some .allowOpaque) tamperedJulianStore
      ⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩ =
      .error (.digestMismatch validJulianDayId validJulianDayCid) := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid validJulianDayCid := rfl
    have hst : tamperedJulianStore validJulianDayCid = some computeYMDWire := by
      unfold tamperedJulianStore storeOfList
      simp only [List.find?, beq_self_eq_true, Option.map_some]
    rw [hst]
    dsimp only
    rw [hchk]
    simp only [hobj, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  have hmembers : resolveMembers integrityPolicy (some .allowOpaque) tamperedJulianStore
      julianDayCallBag.members =
      .error (.digestMismatch validJulianDayId validJulianDayCid) := by
    change resolveMembers integrityPolicy (some .allowOpaque) tamperedJulianStore
      [⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩,
       ⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩] = _
    unfold resolveMembers
    rw [h1]
  have hres : resolveBag integrityPolicy (some .allowOpaque) tamperedJulianStore julianDayCallBag =
      .error (.digestMismatch validJulianDayId validJulianDayCid) :=
    resolveBag_eq_error_of_members julianDayCallBag_wf hmembers
  exact checkJulianDayCutWire_eq_of_error
    (decodeAndResolveSha256_eq_error julianDayCallBag_wire_roundtrip julianDayCallBag_wf hres)

end Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Checks
