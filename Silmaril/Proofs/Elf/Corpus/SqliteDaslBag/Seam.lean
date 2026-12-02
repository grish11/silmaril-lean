module

public import Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Defs
public import Silmaril.Elf.Corpus.SqliteDaslBag.Thms
public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms
public import Silmaril.Elf.Corpus.SqliteLeafSeam.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteDaslBag.Seam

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

/-! ### Reusable soundness lemmas for the checked DASL-to-execution seam -/

theorem decodeAndResolveSha256_eq_ok {irPolicy : DecodePolicy} {bagWire : ByteArray}
    {store : ByteStore} {manifest : BagManifest} {rb : ResolvedBag manifest}
    (hwd : BagManifest.wireDecode? bagWire = some manifest)
    (hwf : manifest.WF)
    (hres : resolveBag integrityPolicy (some irPolicy) store manifest = .ok rb) :
    decodeAndResolveSha256 irPolicy bagWire store = .ok ⟨manifest, rb⟩ := by
  unfold decodeAndResolveSha256 BagManifest.checkedWireDecode?
  rw [hwd]
  simp only [Option.bind_some, BagManifest.checked?, hwf, ↓reduceDIte]
  rw [hres]

theorem decodeAndResolveSha256_eq_error {irPolicy : DecodePolicy} {bagWire : ByteArray}
    {store : ByteStore} {manifest : BagManifest} {err : ResolveError}
    (hwd : BagManifest.wireDecode? bagWire = some manifest)
    (hwf : manifest.WF)
    (hres : resolveBag integrityPolicy (some irPolicy) store manifest = .error err) :
    decodeAndResolveSha256 irPolicy bagWire store = .error (.resolveFailed err) := by
  unfold decodeAndResolveSha256 BagManifest.checkedWireDecode?
  rw [hwd]
  simp only [Option.bind_some, BagManifest.checked?, hwf, ↓reduceDIte]
  rw [hres]

theorem checkJulianDayCutWire_eq_of_ok {bagWire : ByteArray} {store : ByteStore}
    {manifest : BagManifest} {rb : ResolvedBag manifest}
    (hdr : decodeAndResolveSha256 .allowOpaque bagWire store = .ok ⟨manifest, rb⟩) :
    checkJulianDayCutWire bagWire store = checkJulianDayCutBag rb := by
  unfold checkJulianDayCutWire
  rw [hdr]

theorem checkJulianDayCutWire_eq_of_error {bagWire : ByteArray} {store : ByteStore}
    {err : SeamError}
    (hdr : decodeAndResolveSha256 .allowOpaque bagWire store = .error err) :
    checkJulianDayCutWire bagWire store = .error err := by
  unfold checkJulianDayCutWire
  rw [hdr]

theorem checkOgLeafPairWire_eq_of_ok {bagWire : ByteArray} {store : ByteStore}
    {manifest : BagManifest} {rb : ResolvedBag manifest}
    (hdr : decodeAndResolveSha256 .strict bagWire store = .ok ⟨manifest, rb⟩) :
    checkOgLeafPairWire bagWire store = checkOgLeafPairBag rb := by
  unfold checkOgLeafPairWire
  rw [hdr]

theorem decodeAndResolveSha256_sound {irPolicy : DecodePolicy} {bagWire : ByteArray}
    {store : ByteStore} {manifest : BagManifest} {rb : ResolvedBag manifest}
    (h : decodeAndResolveSha256 irPolicy bagWire store = .ok ⟨manifest, rb⟩) :
    BagManifest.wireDecode? bagWire = some manifest ∧
    manifest.WF ∧ manifest.toShape.Valid ∧
    resolveBag integrityPolicy (some irPolicy) store manifest = .ok rb := by
  unfold decodeAndResolveSha256 at h
  cases hdec : BagManifest.checkedWireDecode? bagWire with
  | none => simp [hdec] at h
  | some checked =>
    simp only [hdec] at h
    cases hres : resolveBag integrityPolicy (some irPolicy) store checked.val with
    | error err => simp [hres] at h
    | ok rb0 =>
      simp only [hres] at h
      injection h with hsig
      cases hsig
      have hwd : BagManifest.wireDecode? bagWire = some checked.val := by
        unfold BagManifest.checkedWireDecode? at hdec
        cases hw : BagManifest.wireDecode? bagWire with
        | none => simp [hw] at hdec
        | some m0 =>
          simp only [hw, Option.bind_some, BagManifest.checked?] at hdec
          split at hdec
          · injection hdec with hm; subst hm; rfl
          · cases hdec
      obtain ⟨hwf, hshape, _⟩ := Sha256.resolveBag_sound hres
      exact ⟨hwd, hwf, hshape, hres⟩

theorem checkStrictPairedMember_eq_ok {manifest : BagManifest} {spec : MemberSpec}
    {rb : ResolvedBag manifest} {entry : MemberEntry} {fn : FunctionObj} {env : IrEnvelope}
    (hfind : manifest.findMember? spec.id = some entry)
    (hlook : rb.lookup spec.id = some fn)
    (hty : fn.funcType = spec.expectedType)
    (himpl : fn.impl = .paired .x86_64 spec.expectedBytes false env)
    (hdir : decodeIr .strict env = .ok spec.expectedIr) :
    checkStrictPairedMember spec rb = .ok ⟨entry, fn, env, spec.expectedIr⟩ := by
  unfold checkStrictPairedMember
  rw [hfind, hlook]
  simp [hty, himpl, hdir]

theorem checkOpaqueCaller_eq_ok {manifest : BagManifest} {id : LogicalId}
    {expectedType : FuncType} {rb : ResolvedBag manifest} {entry : MemberEntry}
    {fn : FunctionObj} {env : IrEnvelope} {ob : OpaqueBody}
    (hfind : manifest.findMember? id = some entry)
    (hlook : rb.lookup id = some fn)
    (hty : fn.funcType = expectedType)
    (himpl : fn.impl = .ir env)
    (hdir : decodeIr .allowOpaque env = .ok (.opaque ob)) :
    checkOpaqueCaller id expectedType rb = .ok ⟨entry, fn, ob⟩ := by
  unfold checkOpaqueCaller
  rw [hfind, hlook]
  simp [hty, himpl, hdir]

theorem checkStrictPairedMember_sound {outerPolicy : DecodePolicy} {store : ByteStore}
    {manifest : BagManifest} {rb : ResolvedBag manifest} {spec : MemberSpec}
    {checked : CheckedPairedMember manifest}
    (hres : resolveBag integrityPolicy (some outerPolicy) store manifest = .ok rb)
    (hchk : checkStrictPairedMember spec rb = .ok checked) :
    checked.entry ∈ manifest.members ∧
    checked.entry.id = spec.id ∧
    (∃ bytes, store checked.entry.target = some bytes ∧
      checked.entry.target = objectCid bytes ∧
      FunctionObj.wireDecode? bytes = some checked.fn) ∧
    checked.fn.WF ∧
    checked.fn.id = spec.id ∧
    checked.fn.funcType = spec.expectedType ∧
    checked.fn.impl = .paired .x86_64 spec.expectedBytes false checked.env ∧
    decodeIr .strict checked.env = .ok spec.expectedIr ∧
    checked.ir = spec.expectedIr := by
  unfold checkStrictPairedMember at hchk
  cases hfind : manifest.findMember? spec.id with
  | none => simp [hfind] at hchk
  | some entry =>
    cases hlook : rb.lookup spec.id with
    | none => simp [hfind, hlook] at hchk
    | some fn =>
      simp only [hfind, hlook] at hchk
      have hentryMem : entry ∈ manifest.members := List.mem_of_find?_eq_some hfind
      have hentryId : entry.id = spec.id := by
        have hp := List.find?_some hfind
        simpa using hp
      split at hchk
      · cases hchk
      · rename_i hty
        have htyEq : fn.funcType = spec.expectedType := by simpa using hty
        cases himpl : fn.impl with
        | machineBytes _ _ _ => simp [himpl] at hchk
        | ir _ => simp [himpl] at hchk
        | «opaque» _ => simp [himpl] at hchk
        | paired arch bs hasRel env =>
          cases arch
          simp only [himpl] at hchk
          split at hchk
          · cases hchk
          · rename_i hrel
            have hrelFalse : hasRel = false := by simpa using hrel
            split at hchk
            · cases hchk
            · rename_i hbs
              have hbsEq : bs = spec.expectedBytes := by simpa using hbs
              cases hdir : decodeIr .strict env with
              | error err => simp [hdir] at hchk
              | ok ir =>
                simp only [hdir] at hchk
                split at hchk
                · cases hchk
                · rename_i hir
                  have hirEq : ir = spec.expectedIr := by simpa using hir
                  injection hchk with hchkEq
                  subst hchkEq
                  obtain ⟨_, _, hmembers⟩ := Sha256.resolveBag_sound hres
                  obtain ⟨fn', hlook', _, bytes, hst, hcid, hwd, hfnWF, hfnId, _⟩ :=
                    hmembers entry hentryMem
                  rw [hentryId] at hlook' hfnId
                  rw [hlook] at hlook'
                  injection hlook' with hfnEq
                  subst hfnEq
                  subst hrelFalse hbsEq hirEq
                  exact ⟨hentryMem, hentryId, ⟨bytes, hst, hcid, hwd⟩, hfnWF, hfnId, htyEq,
                    himpl, hdir, rfl⟩

theorem checkOpaqueCaller_sound {outerPolicy : DecodePolicy} {store : ByteStore}
    {manifest : BagManifest} {rb : ResolvedBag manifest} {id : LogicalId}
    {expectedType : FuncType} {checked : CheckedOpaqueCaller manifest}
    (hres : resolveBag integrityPolicy (some outerPolicy) store manifest = .ok rb)
    (hchk : checkOpaqueCaller id expectedType rb = .ok checked) :
    checked.entry ∈ manifest.members ∧
    checked.entry.id = id ∧
    (∃ bytes, store checked.entry.target = some bytes ∧
      checked.entry.target = objectCid bytes ∧
      FunctionObj.wireDecode? bytes = some checked.fn) ∧
    checked.fn.WF ∧
    checked.fn.id = id ∧
    checked.fn.funcType = expectedType ∧
    ∃ env, checked.fn.impl = .ir env ∧ decodeIr .allowOpaque env = .ok (.opaque checked.opaqueBody) := by
  unfold checkOpaqueCaller at hchk
  cases hfind : manifest.findMember? id with
  | none => simp [hfind] at hchk
  | some entry =>
    cases hlook : rb.lookup id with
    | none => simp [hfind, hlook] at hchk
    | some fn =>
      simp only [hfind, hlook] at hchk
      have hentryMem : entry ∈ manifest.members := List.mem_of_find?_eq_some hfind
      have hentryId : entry.id = id := by
        have hp := List.find?_some hfind
        simpa using hp
      split at hchk
      · cases hchk
      · rename_i hty
        have htyEq : fn.funcType = expectedType := by simpa using hty
        cases himpl : fn.impl with
        | machineBytes _ _ _ => simp [himpl] at hchk
        | paired _ _ _ _ => simp [himpl] at hchk
        | «opaque» _ => simp [himpl] at hchk
        | ir env =>
          simp only [himpl] at hchk
          cases hdir : decodeIr .allowOpaque env with
          | error _ => simp [hdir] at hchk
          | ok dec =>
            cases dec with
            | scalarExpr _ => simp [hdir] at hchk
            | scalarCfg _ => simp [hdir] at hchk
            | «opaque» ob =>
              simp only [hdir] at hchk
              injection hchk with hchkEq
              subst hchkEq
              obtain ⟨_, _, hmembers⟩ := Sha256.resolveBag_sound hres
              obtain ⟨fn', hlook', _, bytes, hst, hcid, hwd, hfnWF, hfnId, _⟩ :=
                hmembers entry hentryMem
              rw [hentryId] at hlook' hfnId
              rw [hlook] at hlook'
              injection hlook' with hfnEq
              subst hfnEq
              exact ⟨hentryMem, hentryId, ⟨bytes, hst, hcid, hwd⟩, hfnWF, hfnId, htyEq,
                env, himpl, hdir⟩

theorem checkOpenImport_sound {portName : String} {caller : LogicalId} {site : UInt64}
    {target : Option LogicalId} {symbol : String} {expectedType : FuncType}
    {kind : CallKind} {manifest : BagManifest} {imp : BagImport}
    (h : checkOpenImport portName caller site target symbol expectedType kind manifest = .ok imp) :
    imp ∈ manifest.imports ∧
    imp.portName = portName ∧ imp.caller = caller ∧ imp.site = site ∧
    imp.target = target ∧ imp.symbol = symbol ∧ imp.expectedType = expectedType ∧
    imp.kind = kind ∧
    (∀ w ∈ manifest.wires, ¬ (w.caller = caller ∧ w.site = site)) ∧
    portName ∈ manifest.toShape.imports.map (·.cut.name) := by
  unfold checkOpenImport at h
  split at h
  · cases h
  · rename_i i hfind
    split at h
    · cases h
    · rename_i hnoWire
      injection h with hiEq
      subst hiEq
      have hmem : i ∈ manifest.imports := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨⟨⟨⟨⟨⟨hp, hc⟩, hs⟩, ht⟩, hsym⟩, hty⟩, hk⟩ := hpred
      have hnoWire' : ∀ w ∈ manifest.wires, ¬ (w.caller = caller ∧ w.site = site) := by
        intro w hw ⟨hwc, hws⟩
        apply hnoWire
        exact List.any_eq_true.mpr ⟨w, hw, by simp [hwc, hws]⟩
      have hshapeMem : portName ∈ manifest.toShape.imports.map (·.cut.name) := by
        simp only [BagManifest.toShape, List.map_map, Function.comp_def, List.mem_map]
        exact ⟨i, hmem, hp⟩
      exact ⟨hmem, hp, hc, hs, ht, hsym, hty, hk, hnoWire', hshapeMem⟩

theorem checkAmbientExport_sound {portName : String} {target : LogicalId} {symbol : String}
    {expectedType : FuncType} {manifest : BagManifest} {exp : BagExport}
    (h : checkAmbientExport portName target symbol expectedType manifest = .ok exp) :
    exp ∈ manifest.exports ∧
    exp.portName = portName ∧ exp.target = target ∧ exp.fromSite = none ∧
    exp.symbol = symbol ∧ exp.exportedType = expectedType ∧
    portName ∈ manifest.toShape.exports.map (·.cut.name) := by
  unfold checkAmbientExport at h
  split at h
  · cases h
  · rename_i e hfind
    split at h
    · rename_i hpred
      injection h with heEq
      subst heEq
      have hmem : e ∈ manifest.exports := List.mem_of_find?_eq_some hfind
      have hname : e.portName = portName := by simpa using List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨⟨⟨ht, hfs⟩, hsym⟩, hty⟩ := hpred
      have hshapeMem : portName ∈ manifest.toShape.exports.map (·.cut.name) := by
        simp only [BagManifest.toShape, List.map_map, Function.comp_def, List.mem_map]
        exact ⟨e, hmem, hname⟩
      exact ⟨hmem, hname, ht, hfs, hsym, hty, hshapeMem⟩
    · cases h

/-! ### 1. End-to-end composed theorem: `computeYMD -> validJulianDay` linked cut -/

/-- Composed DASL-bag-to-execution theorem for the pinned SQLite 3.54.1 ET_REL
`computeYMD -> validJulianDay` cut.

Consumes raw canonical DRISL `bagWire` + content-addressed `store` via
`checkJulianDayCutWire` (mandatory `Sha256.integrityPolicy`), together with
actual ET_REL binding `Call.Bound raw` and machine entry `Call.Ready raw pre`,
and derives:
1. Canonical DASL decode, well-formedness, and `Shape.Valid`.
2. Exact SHA-256 content-addressed resolution of `validJulianDay` (paired bytes +
   strict acyclic `ScalarCfg`) and `computeYMD` (explicitly `.opaque`, never
   admitted as behavioral evidence).
3. Exact internal call wire agreement with `Call.link.flatten` and explicit
   preservation of the open unresolved `datetimeError` import.
4. End-to-end linked native x86 and register-IR runs (`Step.Within w.flatten`),
   exact stack/RIP restoration, confined 8-byte stack-slot write
   (`Memory.WritesOnly`), and exact return-value equality between native `eax`
   and pure evaluation of the RESOLVED DASL `ScalarCfg`. -/
theorem julianDay_dasl_cut_exec_sound {bagWire : ByteArray} {store : ByteStore}
    {witness : JulianDayCutWitness} {raw : Silmaril.Formats.ELF.Bytes} {pre : MState}
    (hcheck : checkJulianDayCutWire bagWire store = .ok witness)
    (bound : SqliteJulianDay.Bag.Call.Bound raw)
    (ready : SqliteJulianDay.Bag.Call.Ready raw pre)
    (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let slot := SqliteJulianDay.Bag.Call.stackSlot pre
    let w := SqliteJulianDay.Bag.Call.link slot tailEffects
    let trace := [SqliteJulianDay.Bag.Call.store slot, SqliteJulianDay.Bag.Call.load slot]
    BagManifest.wireDecode? bagWire = some witness.manifest ∧
    witness.manifest.WF ∧
    witness.manifest.toShape.Valid ∧
    (∃ calleeBytes, store witness.callee.entry.target = some calleeBytes ∧
      witness.callee.entry.target = objectCid calleeBytes ∧
      FunctionObj.wireDecode? calleeBytes = some witness.callee.fn ∧
      witness.callee.fn.impl =
        .paired .x86_64 (bytesOfX86 SqliteJulianDay.object.body) false witness.callee.env ∧
      witness.callee.fn.funcType = validJulianDayObj.funcType ∧
      witness.calleeCfg = validJulianDayCfg) ∧
    (∃ callerBytes callerEnv, store witness.caller.entry.target = some callerBytes ∧
      witness.caller.entry.target = objectCid callerBytes ∧
      FunctionObj.wireDecode? callerBytes = some witness.caller.fn ∧
      witness.caller.fn.impl = .ir callerEnv ∧
      decodeIr .allowOpaque callerEnv = .ok (.opaque witness.caller.opaqueBody)) ∧
    witness.manifest.toShape.wires = w.flatten.wires ∧
    "computeYMD+0x12b:datetimeError" ∈ witness.manifest.toShape.imports.map (·.cut.name) ∧
    (∀ bw ∈ witness.manifest.wires, ¬ (bw.caller = computeYMDId ∧ bw.site = 0x12b)) ∧
    "validJulianDay" ∈ witness.manifest.toShape.exports.map (·.cut.name) ∧
    ∃ final,
      Run (Step.Within w.flatten (w.wiredStep (SqliteJulianDay.Bag.Call.assemblyStep raw slot)))
        SqliteJulianDay.Bag.Call.caller pre trace none final ∧
      Run (Step.Within w.flatten (w.wiredStep (SqliteJulianDay.Bag.Call.irStep raw slot)))
        SqliteJulianDay.Bag.Call.caller pre trace none final ∧
      final.core.rip = SqliteJulianDay.Bag.Call.continuation ∧
      final.core.read .rsp = pre.core.read .rsp ∧
      Memory.WritesOnly pre.memory final.memory slot 8 ∧
      witness.calleeCfg.evalPure 4 [.v64 (pre.core.read .rdi)] =
        some (some (.v32 ((final.core.read .rax).setWidth 32))) := by
  unfold checkJulianDayCutWire at hcheck
  cases hdr : decodeAndResolveSha256 .allowOpaque bagWire store with
  | error err => simp [hdr] at hcheck
  | ok pair =>
    rcases pair with ⟨manifest, rb⟩
    simp only [hdr] at hcheck
    obtain ⟨hwd, hwf, hshape, hres⟩ := decodeAndResolveSha256_sound hdr
    unfold checkJulianDayCutBag at hcheck
    cases hcal : checkStrictPairedMember validJulianDaySpec rb with
    | error err => simp [hcal] at hcheck
    | ok callee =>
      simp only [hcal] at hcheck
      cases hclr : checkOpaqueCaller computeYMDId computeYMDObj.funcType rb with
      | error err => simp [hclr] at hcheck
      | ok caller =>
        simp only [hclr] at hcheck
        split at hcheck
        · cases hcheck
        · rename_i hwires
          have hwiresEq : manifest.wires = [expectedJulianDayWire] := by simpa using hwires
          cases himp : checkOpenImport
              "computeYMD+0x12b:datetimeError" computeYMDId 0x12b (some datetimeErrorId)
              "datetimeError" sysvPtrToVoidReadWrite .tail manifest with
          | error err => simp [himp] at hcheck
          | ok openImp =>
            simp only [himp] at hcheck
            cases hexp : checkAmbientExport
                "validJulianDay" validJulianDayId "validJulianDay"
                validJulianDayObj.funcType manifest with
            | error err => simp [hexp] at hcheck
            | ok exp =>
              simp only [hexp] at hcheck
              obtain ⟨_, _, ⟨cBytes, hcst, hccid, hcwd⟩, _, _, hcty, hcimpl, _, hcir⟩ :=
                checkStrictPairedMember_sound hres hcal
              obtain ⟨_, _, ⟨rBytes, hrst, hrcid, hrwd⟩, _, _, _, rEnv, hrimpl, hrdir⟩ :=
                checkOpaqueCaller_sound hres hclr
              obtain ⟨_, _, _, _, _, _, _, _, hnoClose, himpMem⟩ := checkOpenImport_sound himp
              obtain ⟨_, _, _, _, _, _, hexpMem⟩ := checkAmbientExport_sound hexp
              rw [hcir] at hcheck
              simp only [validJulianDaySpec] at hcheck
              injection hcheck with hwEq
              subst hwEq
              have hflat := SqliteJulianDay.Bag.Call.flattened
                (SqliteJulianDay.Bag.Call.stackSlot pre) tailEffects
              have hwiresShape : manifest.toShape.wires =
                  (SqliteJulianDay.Bag.Call.link (SqliteJulianDay.Bag.Call.stackSlot pre)
                    tailEffects).flatten.wires := by
                rw [hflat.2.2.1]
                simp [BagManifest.toShape, hwiresEq, expectedJulianDayWire,
                  computeYMDId, validJulianDayId, LogicalId.toFunctionId,
                  SqliteJulianDay.Bag.Call.caller, SqliteJulianDay.Bag.Call.callSite,
                  SqliteJulianDay.Bag.leaf]
              obtain ⟨final, hrunAsm, hrunIr, hrip, hrsp, hrax, hmem⟩ :=
                SqliteJulianDay.Bag.Call.linkedCut bound ready tailEffects
              have hcfgEval : validJulianDayCfg.evalPure 4 [.v64 (pre.core.read .rdi)] =
                  some (some (.v32 ((final.core.read .rax).setWidth 32))) := by
                rw [hrax]
                exact validJulianDayCfg_eval_eq_result (pre.core.read .rdi)
              exact ⟨hwd, hwf, hshape,
                ⟨cBytes, hcst, hccid, hcwd, hcimpl, hcty, rfl⟩,
                ⟨rBytes, rEnv, hrst, hrcid, hrwd, hrimpl, hrdir⟩,
                hwiresShape, himpMem, hnoClose, hexpMem,
                ⟨final, hrunAsm, hrunIr, hrip, hrsp, hmem, hcfgEval⟩⟩

/-! ### 2. End-to-end composed theorem: strict-resolved `-Og` loader-to-execution seam -/

/-- Composed strict-resolved DASL-bag-to-loader execution theorem for pinned
SQLite 3.54.1 GCC `-Og` `libsqlite3.so` leaves (`sqlite3_threadsafe` and
`sqlite3Get4byte`).

Enforces mandatory `Sha256.integrityPolicy` and `.strict` IR policy (zero opaque
bodies admitted), and composes the resolved bag with `SqliteLeafSeam`'s
`Dyn.ExeLoaded` loader theorems. -/
theorem ogLeafPair_dasl_exeLoaded_sound {bagWire : ByteArray} {store : ByteStore}
    {witness : OgLeafPairWitness} {fs : List Blob} {bs : List Word}
    {ifn : Word → Option Word} {res : Word} {m : MState}
    (hcheck : checkOgLeafPairWire bagWire store = .ok witness)
    (loaded : Dyn.ExeLoaded (SqliteBufferLeaves.Og.file :: fs) (0#64 :: bs) ifn false res m.memory) :
    BagManifest.wireDecode? bagWire = some witness.manifest ∧
    witness.manifest.WF ∧
    witness.manifest.toShape.Valid ∧
    (∃ tsBytes, store witness.threadsafe.entry.target = some tsBytes ∧
      witness.threadsafe.entry.target = objectCid tsBytes ∧
      FunctionObj.wireDecode? tsBytes = some witness.threadsafe.fn ∧
      witness.threadsafe.fn.impl =
        .paired .x86_64 (bytesOfX86 SqliteAssembly.returnOne.bytes) false witness.threadsafe.env ∧
      witness.threadsafe.fn.funcType = threadsafeObj.funcType) ∧
    (∃ g4Bytes, store witness.get4.entry.target = some g4Bytes ∧
      witness.get4.entry.target = objectCid g4Bytes ∧
      FunctionObj.wireDecode? g4Bytes = some witness.get4.fn ∧
      witness.get4.fn.impl =
        .paired .x86_64 (bytesOfX86 SqliteBufferLeaves.Og.get4.code) false witness.get4.env ∧
      witness.get4.fn.funcType = get4Obj.funcType) ∧
    (∀ exit : Word,
      m.core.rip = BitVec.ofNat 64 SqliteTranslationRecord.threadsafeDecl.extent.va.toNat →
      PureLeaf.CallReady m exit →
      ∃ final,
        PureLeaf.FirstReturn exit (m.core.read .rsp).toNat 1 m final ∧
        Reaches Open9.step m final ∧
        final.core.rip = exit ∧
        final.memory = m.memory ∧
        (∀ xs, (final.core.read .rax).setWidth 32 = witness.threadsafePureLeaf.eval xs) ∧
        (∀ s : Silmaril.Process.Syscall.State,
          s.exited = none → s.memory = m.memory →
          Proc.Runs Process.CLI.X86Linux.isa Env.linux ⟨m.core, s⟩ [] ⟨final.core, s⟩)) ∧
    (∀ exit : Word,
      BufferLeaf.Entry m (0#64 + BitVec.ofNat 64 SqliteBufferLeaves.Og.get4.address) exit →
      BufferLeaf.Effect .get4 (0#64 + BitVec.ofNat 64 SqliteBufferLeaves.Og.get4.address)
        SqliteBufferLeaves.Og.get4.code m exit ∧
      BufferLeaf.IR.Implements witness.get4BufferIr .get4) := by
  unfold checkOgLeafPairWire at hcheck
  cases hdr : decodeAndResolveSha256 .strict bagWire store with
  | error err => simp [hdr] at hcheck
  | ok pair =>
    rcases pair with ⟨manifest, rb⟩
    simp only [hdr] at hcheck
    obtain ⟨hwd, hwf, hshape, hres⟩ := decodeAndResolveSha256_sound hdr
    unfold checkOgLeafPairBag at hcheck
    cases hts : checkStrictPairedMember threadsafeSpec rb with
    | error err => simp [hts] at hcheck
    | ok ts =>
      simp only [hts] at hcheck
      cases hg4 : checkStrictPairedMember get4Spec rb with
      | error err => simp [hg4] at hcheck
      | ok g4 =>
        simp only [hg4] at hcheck
        split at hcheck
        · cases hcheck
        · cases htsExp : checkAmbientExport "sqlite3_threadsafe" threadsafeId
              "sqlite3_threadsafe" threadsafeObj.funcType manifest with
          | error err => simp [htsExp] at hcheck
          | ok tsExp =>
            simp only [htsExp] at hcheck
            cases hg4Exp : checkAmbientExport "sqlite3Get4byte" get4Id
                "sqlite3Get4byte" get4Obj.funcType manifest with
            | error err => simp [hg4Exp] at hcheck
            | ok g4Exp =>
              simp only [hg4Exp] at hcheck
              obtain ⟨_, _, ⟨tsBytes, htsst, htscid, htswd⟩, _, _, htsty, htsimpl, _, htsir⟩ :=
                checkStrictPairedMember_sound hres hts
              obtain ⟨_, _, ⟨g4Bytes, hg4st, hg4cid, hg4wd⟩, _, _, hg4ty, hg4impl, _, hg4ir⟩ :=
                checkStrictPairedMember_sound hres hg4
              rw [htsir, hg4ir] at hcheck
              simp only [threadsafeSpec, get4Spec, threadsafe_ir_projects_to_pureLeaf.1,
                get4_ir_projects_to_bufferLeaf.1] at hcheck
              injection hcheck with hwEq
              subst hwEq
              refine ⟨hwd, hwf, hshape,
                ⟨tsBytes, htsst, htscid, htswd, htsimpl, htsty⟩,
                ⟨g4Bytes, hg4st, hg4cid, hg4wd, hg4impl, hg4ty⟩, ?_, ?_⟩
              · intro exit hrip hcall
                obtain ⟨final, hfr, ho9, hrax, hfrip, hmem, hcli⟩ :=
                  SqliteLeafSeam.og_threadsafe_of_exeLoaded loaded hrip hcall
                refine ⟨final, hfr, ho9, hfrip, hmem, ?_, hcli⟩
                intro xs
                rw [hrax]
                rfl
              · intro exit hentry
                exact ⟨SqliteLeafSeam.og_get4_of_exeLoaded loaded hentry,
                  get4_ir_projects_to_bufferLeaf.2⟩

end Silmaril.Proofs.Elf.Corpus.SqliteDaslBag.Seam
