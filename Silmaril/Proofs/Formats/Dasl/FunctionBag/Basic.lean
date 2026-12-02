module

public import Silmaril.Formats.Dasl.FunctionBag.Defs
public import Silmaril.Formats.Dasl.BasicIr.Thms
public import Silmaril.Formats.Dasl.Wire.Canonical.Thms

public section

namespace Silmaril.Proofs.Formats.Dasl.FunctionBag

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag

theorem mkObjectCid_isObject {digest : List UInt8} (hlen : digest.length = 32) :
    Wire.IsObjectCid (mkObjectCid digest hlen) := rfl

theorem mkRawCid_isRaw {digest : List UInt8} (hlen : digest.length = 32) :
    Wire.IsRawCid (mkRawCid digest hlen) := rfl

theorem mkObjectCid_validLink {digest : List UInt8} (hlen : digest.length = 32) :
    Wire.ValidLink (.obj (mkObjectCid digest hlen)) := rfl

theorem mkRawCid_validLink {digest : List UInt8} (hlen : digest.length = 32) :
    Wire.ValidLink (.blob (mkRawCid digest hlen)) := rfl

theorem uint64_lt_trans {a b c : UInt64} (h1 : a < b) (h2 : b < c) : a < c :=
  UInt64.lt_iff_toNat_lt.mpr (Nat.lt_trans (UInt64.lt_iff_toNat_lt.mp h1) (UInt64.lt_iff_toNat_lt.mp h2))

theorem logicalIdLT_trans (a b c : LogicalId) (h1 : logicalIdLT a b) (h2 : logicalIdLT b c) :
    logicalIdLT a c := by
  unfold logicalIdLT at *
  rcases h1 with h1 | ⟨e1, s1⟩ <;> rcases h2 with h2 | ⟨e2, s2⟩
  · exact Or.inl (uint64_lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, uint64_lt_trans s1 s2⟩

theorem logicalIdLT_irrefl (a : LogicalId) : ¬ logicalIdLT a a := by
  unfold logicalIdLT
  simp

theorem logicalId_toFunctionId_injective : Function.Injective LogicalId.toFunctionId := by
  intro a b h
  cases a; cases b
  simp only [LogicalId.toFunctionId, Silmaril.Semantics.FunctionBag.FunctionId.mk.injEq] at h
  have h1 : _ = _ := UInt64.toNat_inj.mp h.1
  have h2 : _ = _ := UInt64.toNat_inj.mp h.2
  subst h1; subst h2; rfl

theorem isChain_pairwise_of_trans {α : Type} {R : α → α → Prop}
    (trans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {xs : List α}, xs.IsChain R → xs.Pairwise R
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [List.isChain_cons_cons] at h
    have ih := isChain_pairwise_of_trans trans h.2
    refine .cons ?_ ih
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact h.1
    · exact trans a b y h.1 (List.rel_of_pairwise_cons ih hrest)

theorem isChain_nodup {α : Type} {R : α → α → Prop}
    (trans : ∀ a b c, R a b → R b c → R a c)
    (irrefl : ∀ a, ¬ R a a)
    {xs : List α} (hchain : xs.IsChain R) : xs.Nodup :=
  (isChain_pairwise_of_trans trans hchain).imp (fun {a b} (hab : R a b) (heq : a = b) =>
    irrefl a (heq ▸ hab))

theorem memberIds_nodup {m : BagManifest} (h : m.WF) : m.memberIds.Nodup :=
  isChain_nodup logicalIdLT_trans logicalIdLT_irrefl h.2.2.1

theorem importPorts_nodup {m : BagManifest} (h : m.WF) :
    (m.imports.map BagImport.portName).Nodup :=
  isChain_nodup (R := (· < ·)) (fun _ _ _ h1 h2 => lt_trans h1 h2) (fun a => lt_irrefl a)
    h.2.2.2.2.2.2.1

theorem exportPorts_nodup {m : BagManifest} (h : m.WF) :
    (m.exports.map BagExport.portName).Nodup :=
  isChain_nodup (R := (· < ·)) (fun _ _ _ h1 h2 => lt_trans h1 h2) (fun a => lt_irrefl a)
    h.2.2.2.2.2.2.2.2.1

theorem wire_canonical_pair (tree : Shallow Wire.Cid)
    (valid : ∀ link ∈ Silmaril.Formats.Cbor.Drisl.links (Wire.toOrdered tree), Wire.ValidLink link)
    (bounded : (Wire.canonicalModel tree).Encodable)
    (ordered : Silmaril.Formats.Cbor.Drisl.canonicalMaps (Wire.canonicalModel tree) = true) :
    Wire.renderBounded? tree = some (Wire.canonicalModel tree).encode.toByteArray ∧
      Wire.parse? (Wire.canonicalModel tree).encode.toByteArray = some tree := by
  have ⟨_, hp⟩ := Wire.canonical_roundtrip tree valid bounded ordered
  exact ⟨Wire.renderBounded_of_parse hp, hp⟩

theorem functionObj_check_iff (fn : FunctionObj) : fn.check = true ↔ fn.WF := by
  simp [FunctionObj.check]

theorem functionObj_dasl_roundtrip (fn : FunctionObj) :
    FunctionObj.fromDasl? fn.toDasl = some fn :=
  Shape.functionObj.recovers fn

theorem functionObj_wire_roundtrip {fn : FunctionObj} {bytes : ByteArray}
    (encoded : fn.wireEncode? = some bytes) :
    FunctionObj.wireDecode? bytes = some fn := by
  unfold FunctionObj.wireDecode?
  rw [Wire.parse_renderBounded encoded]
  exact functionObj_dasl_roundtrip fn

theorem functionObj_checkedWire_roundtrip {fn : CheckedFunctionObj} {bytes : ByteArray}
    (encoded : fn.val.wireEncode? = some bytes) :
    FunctionObj.checkedWireDecode? bytes = some fn := by
  unfold FunctionObj.checkedWireDecode?
  rw [functionObj_wire_roundtrip encoded]
  simp [FunctionObj.checked?, fn.property]

theorem bagManifest_check_iff (m : BagManifest) : m.check = true ↔ m.WF := by
  simp [BagManifest.check]

theorem bagManifest_dasl_roundtrip (m : BagManifest) :
    BagManifest.fromDasl? m.toDasl = some m :=
  Shape.bagManifest.recovers m

theorem bagManifest_wire_roundtrip {m : BagManifest} {bytes : ByteArray}
    (encoded : m.wireEncode? = some bytes) :
    BagManifest.wireDecode? bytes = some m := by
  unfold BagManifest.wireDecode?
  rw [Wire.parse_renderBounded encoded]
  exact bagManifest_dasl_roundtrip m

theorem bagManifest_checkedWire_roundtrip {m : CheckedBagManifest} {bytes : ByteArray}
    (encoded : m.val.wireEncode? = some bytes) :
    BagManifest.checkedWireDecode? bytes = some m := by
  unfold BagManifest.checkedWireDecode?
  rw [bagManifest_wire_roundtrip encoded]
  simp [BagManifest.checked?, m.property]

/-- Projection coherence: every well-formed DASL `BagManifest` projects to a
valid `Silmaril.Semantics.FunctionBag.Shape`. -/
theorem bagManifest_wf_toShape_valid {m : BagManifest} (h : m.WF) :
    m.toShape.Valid := by
  unfold Silmaril.Semantics.FunctionBag.Shape.Valid
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnodup : m.memberIds.Nodup := memberIds_nodup h
    have hmap : m.toShape.members = m.memberIds.map LogicalId.toFunctionId := by
      simp [BagManifest.toShape, BagManifest.memberIds, List.map_map]
    rw [hmap]
    exact hnodup.map logicalId_toFunctionId_injective
  · have hnodup := importPorts_nodup h
    have hmap : m.toShape.imports.map (·.cut.name) = m.imports.map BagImport.portName := by
      simp [BagManifest.toShape, List.map_map, Function.comp_def]
    rw [hmap]; exact hnodup
  · have hnodup := exportPorts_nodup h
    have hmap : m.toShape.exports.map (·.cut.name) = m.exports.map BagExport.portName := by
      simp [BagManifest.toShape, List.map_map, Function.comp_def]
    rw [hmap]; exact hnodup
  · intro w hw
    simp only [BagManifest.toShape, List.mem_map] at hw
    obtain ⟨bw, hbw, rfl⟩ := hw
    obtain ⟨hcaller, htarget⟩ := h.2.2.2.2.2.1 bw hbw
    simp only [BagManifest.toShape, List.mem_map]
    simp only [BagManifest.memberIds, List.mem_map] at hcaller htarget
    obtain ⟨mc, hmc, hmcEq⟩ := hcaller
    obtain ⟨mt, hmt, hmtEq⟩ := htarget
    exact ⟨⟨mc, hmc, by rw [hmcEq]⟩, ⟨mt, hmt, by rw [hmtEq]⟩⟩
  · intro imp himp
    simp only [BagManifest.toShape, List.mem_map] at himp
    obtain ⟨bi, hbi, rfl⟩ := himp
    obtain ⟨_, hcaller, _⟩ := h.2.2.2.2.2.2.2.1 bi hbi
    simp only [BagManifest.toShape, List.mem_map, List.mem_singleton]
    constructor
    · simp only [BagManifest.memberIds, List.mem_map] at hcaller
      obtain ⟨mc, hmc, hmcEq⟩ := hcaller
      exact ⟨mc, hmc, by rw [hmcEq]⟩
    · intro e he
      subst he
      cases bi.expectedType.abi.memoryEffect <;> simp
  · intro exp hexp
    simp only [BagManifest.toShape, List.mem_map] at hexp
    obtain ⟨be, hbe, rfl⟩ := hexp
    obtain ⟨_, htarget, _, _⟩ := h.2.2.2.2.2.2.2.2.2.1 be hbe
    simp only [BagManifest.toShape, List.mem_map, List.mem_singleton]
    constructor
    · simp only [BagManifest.memberIds, List.mem_map] at htarget
      obtain ⟨mt, hmt, hmtEq⟩ := htarget
      exact ⟨mt, hmt, by rw [hmtEq]⟩
    · intro e he
      subst he
      cases be.exportedType.abi.memoryEffect <;> simp

/-- Exact per-member soundness of `resolveMember`: successful resolution guarantees
valid object CID codec, backing store bytes, satisfaction of `integrity`, canonical
DRISL wire decoding, `FunctionObj.WF`, exact logical ID equality, exact ABI/type
interface equality, and IR dialect acceptance when an IR policy is active. -/
theorem resolveMember_sound {integrity : IntegrityPolicy} {irPolicy : Option DecodePolicy}
    {store : ByteStore} {entry : MemberEntry} {fn : FunctionObj}
    (h : resolveMember integrity irPolicy store entry = .ok fn) :
    Wire.IsObjectCid entry.target ∧
    ∃ bytes, store entry.target = some bytes ∧
      integrity.Satisfied entry.target bytes ∧
      FunctionObj.wireDecode? bytes = some fn ∧
      fn.WF ∧ fn.id = entry.id ∧ fn.funcType = entry.declaredType ∧
      (∀ policy env, irPolicy = some policy → fn.impl.envelope? = some env →
        ∃ dec, decodeIr policy env = .ok dec) := by
  unfold resolveMember at h
  split at h
  · cases h
  · rename_i hobj
    have hobj' : Wire.IsObjectCid entry.target := by simpa using hobj
    cases hst : store entry.target with
    | none => simp [hst] at h
    | some bytes =>
      simp only [hst] at h
      split at h
      · cases h
      · rename_i hinteg
        have hinteg' : integrity.Satisfied entry.target bytes := by
          cases integrity with
          | decodeOnly => trivial
          | verifyWith f => simpa [IntegrityPolicy.check, IntegrityPolicy.Satisfied] using hinteg
        cases hparse : Wire.parse? bytes with
        | none => simp [hparse] at h
        | some tree =>
          simp only [hparse] at h
          cases hdec : FunctionObj.fromDasl? tree with
          | none => simp [hdec] at h
          | some fn0 =>
            simp only [hdec] at h
            split at h
            · cases h
            · rename_i hfnCheck
              have hfnWF : fn0.WF := (functionObj_check_iff fn0).mp (by simpa using hfnCheck)
              split at h
              · cases h
              · rename_i hid
                have hid' : fn0.id = entry.id := by simpa using hid
                split at h
                · cases h
                · rename_i hty
                  have hty' : fn0.funcType = entry.declaredType := by simpa using hty
                  have hwire : FunctionObj.wireDecode? bytes = some fn0 := by
                    simp [FunctionObj.wireDecode?, hparse, hdec]
                  cases hir : irPolicy with
                  | none =>
                    simp only [hir] at h
                    injection h with hfnEq
                    subst hfnEq
                    exact ⟨hobj', bytes, rfl, hinteg', hwire, hfnWF, hid', hty',
                      fun _ _ hp _ => by cases hp⟩
                  | some policy =>
                    simp only [hir] at h
                    cases henv : fn0.impl.envelope? with
                    | none =>
                      simp only [henv] at h
                      injection h with hfnEq
                      subst hfnEq
                      exact ⟨hobj', bytes, rfl, hinteg', hwire, hfnWF, hid', hty',
                        fun _ _ _ he => by rw [henv] at he; cases he⟩
                    | some env =>
                      simp only [henv] at h
                      cases hdir : decodeIr policy env with
                      | error err => simp [hdir] at h
                      | ok dec =>
                        simp only [hdir] at h
                        injection h with hfnEq
                        subst hfnEq
                        refine ⟨hobj', bytes, rfl, hinteg', hwire, hfnWF, hid', hty', ?_⟩
                        intro p' env' hp' henv'
                        injection hp' with hpEq
                        subst hpEq
                        rw [henv] at henv'
                        injection henv' with heEq
                        subst heEq
                        exact ⟨dec, hdir⟩

theorem resolveMembers_sound {integrity : IntegrityPolicy} {irPolicy : Option DecodePolicy}
    {store : ByteStore} :
    ∀ {members : List MemberEntry} {pairs : List (MemberEntry × FunctionObj)},
      resolveMembers integrity irPolicy store members = .ok pairs →
      ∀ p ∈ pairs, resolveMember integrity irPolicy store p.1 = .ok p.2
  | [], pairs, h => by
    simp [resolveMembers] at h
    subst h
    intro _ hp
    cases hp
  | entry :: rest, pairs, h => by
    unfold resolveMembers at h
    cases h1 : resolveMember integrity irPolicy store entry with
    | error err => simp [h1] at h
    | ok fn =>
      simp only [h1] at h
      cases h2 : resolveMembers integrity irPolicy store rest with
      | error err => simp [h2] at h
      | ok tail =>
        simp only [h2] at h
        injection h with heq
        subst heq
        intro p hp
        rcases List.mem_cons.mp hp with rfl | htail
        · exact h1
        · exact resolveMembers_sound h2 p htail

theorem find?_pair_of_nodup_fst {α β : Type} {f : α → β} [DecidableEq β]
    {xs : List (α × FunctionObj)} (hnodup : (xs.map (fun p => f p.1)).Nodup)
    {p : α × FunctionObj} (hmem : p ∈ xs) :
    xs.find? (fun q => f q.1 == f p.1) = some p := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.find?]
    · have hne : f hd.1 ≠ f p.1 := by
        intro heq
        exact hnodup.1 (heq ▸ List.mem_map.mpr ⟨p, htl, rfl⟩)
      have hbeq : (f hd.1 == f p.1) = false := beq_false_of_ne hne
      simp only [List.find?, hbeq]
      exact ih hnodup.2 htl

/-- Full soundness of `resolveBag`:
1. Manifest is well-formed and projects to a valid `Semantics.FunctionBag.Shape`.
2. Every manifest member entry resolves in `store` to a unique `FunctionObj` found
   by both `resolved.lookup` and `resolved.toFunctionBag.body`, matching its CID
   (including `integrity.Satisfied`), canonical DRISL wire, `FunctionObj.WF`,
   logical ID, declared ABI/type interface, and optional IR policy.
3. Every export port resolves to a `FunctionObj` whose `funcType` equals `exportedType`.
4. Every internal call wire has both caller and target resolved in `resolved`. -/
theorem resolveBag_sound {integrity : IntegrityPolicy} {irPolicy : Option DecodePolicy}
    {store : ByteStore} {manifest : BagManifest} {resolved : ResolvedBag manifest}
    (h : resolveBag integrity irPolicy store manifest = .ok resolved) :
    manifest.WF ∧ manifest.toShape.Valid ∧
    (∀ entry ∈ manifest.members,
      ∃ fn, resolved.lookup entry.id = some fn ∧
        (∀ hmem : entry.id.toFunctionId ∈ manifest.toShape.members,
          resolved.toFunctionBag.body ⟨entry.id.toFunctionId, hmem⟩ = fn) ∧
        Wire.IsObjectCid entry.target ∧
        ∃ bytes, store entry.target = some bytes ∧
          integrity.Satisfied entry.target bytes ∧
          FunctionObj.wireDecode? bytes = some fn ∧
          fn.WF ∧ fn.id = entry.id ∧ fn.funcType = entry.declaredType ∧
          (∀ policy env, irPolicy = some policy → fn.impl.envelope? = some env →
            ∃ dec, decodeIr policy env = .ok dec)) ∧
    (∀ exp ∈ manifest.exports,
      ∃ fn, resolved.lookup exp.target = some fn ∧ fn.funcType = exp.exportedType) ∧
    (∀ w ∈ manifest.wires,
      (∃ fnCaller, resolved.lookup w.caller = some fnCaller) ∧
      (∃ fnTarget, resolved.lookup w.target = some fnTarget)) := by
  unfold resolveBag at h
  split at h
  · rename_i hwf
    split at h
    · cases h
    · rename_i pairs hres
      injection h with hrbEq
      subst hrbEq
      have hshape : manifest.toShape.Valid := bagManifest_wf_toShape_valid hwf
      have hcov : pairs.map Prod.fst = manifest.members := resolveMembers_map_fst hres
      have hnodupIds : (pairs.map (fun p => p.1.id)).Nodup := by
        have : pairs.map (fun p => p.1.id) = manifest.memberIds := by
          rw [BagManifest.memberIds, ← hcov, List.map_map]
          rfl
        rw [this]
        exact memberIds_nodup hwf
      have hnodupFids : (pairs.map (fun p => p.1.id.toFunctionId)).Nodup := by
        have : pairs.map (fun p => p.1.id.toFunctionId) =
            (pairs.map (fun p => p.1.id)).map LogicalId.toFunctionId := by
          rw [List.map_map]; rfl
        rw [this]
        exact hnodupIds.map logicalId_toFunctionId_injective
      have hmembers : ∀ entry ∈ manifest.members,
          ∃ fn, ResolvedBag.lookup ⟨hwf, pairs, hcov⟩ entry.id = some fn ∧
            (∀ hmem : entry.id.toFunctionId ∈ manifest.toShape.members,
              (ResolvedBag.toFunctionBag ⟨hwf, pairs, hcov⟩).body ⟨entry.id.toFunctionId, hmem⟩ = fn) ∧
            Wire.IsObjectCid entry.target ∧
            ∃ bytes, store entry.target = some bytes ∧
              integrity.Satisfied entry.target bytes ∧
              FunctionObj.wireDecode? bytes = some fn ∧
              fn.WF ∧ fn.id = entry.id ∧ fn.funcType = entry.declaredType ∧
              (∀ policy env, irPolicy = some policy → fn.impl.envelope? = some env →
                ∃ dec, decodeIr policy env = .ok dec) := by
        intro entry hentry
        have hentry' : entry ∈ pairs.map Prod.fst := hcov.symm ▸ hentry
        obtain ⟨p, hp, hpfst⟩ := List.mem_map.mp hentry'
        have hrm := resolveMembers_sound hres p hp
        rw [hpfst] at hrm
        have hsound := resolveMember_sound hrm
        have hfindId : pairs.find? (fun q => q.1.id == entry.id) = some p := by
          have := find?_pair_of_nodup_fst (f := MemberEntry.id) hnodupIds hp
          simpa [hpfst] using this
        have hfindFid : pairs.find? (fun q => q.1.id.toFunctionId == entry.id.toFunctionId) = some p := by
          have := find?_pair_of_nodup_fst (f := fun e : MemberEntry => e.id.toFunctionId) hnodupFids hp
          simpa [hpfst] using this
        refine ⟨p.2, ?_, ?_, hsound⟩
        · simp [ResolvedBag.lookup, hfindId]
        · intro hmem
          dsimp only [ResolvedBag.toFunctionBag]
          split
          · rename_i q hq
            rw [hfindFid] at hq
            injection hq with hqp
            subst hqp
            rfl
          · rename_i hnone
            rw [hfindFid] at hnone
            cases hnone
      refine ⟨hwf, hshape, hmembers, ?_, ?_⟩
      · intro exp hexp
        obtain ⟨_, _, _, entry, hentry, hidEq, htyEq⟩ := hwf.2.2.2.2.2.2.2.2.2.1 exp hexp
        obtain ⟨fn, hlook, _, _, _, _, _, _, _, _, hfnTy, _⟩ := hmembers entry hentry
        exact ⟨fn, hidEq ▸ hlook, hfnTy.trans htyEq⟩
      · intro w hw
        obtain ⟨hcaller, htarget⟩ := hwf.2.2.2.2.2.1 w hw
        simp only [BagManifest.memberIds, List.mem_map] at hcaller htarget
        obtain ⟨ec, hec, hecEq⟩ := hcaller
        obtain ⟨et, het, hetEq⟩ := htarget
        obtain ⟨fnc, hlc, _⟩ := hmembers ec hec
        obtain ⟨fnt, hlt, _⟩ := hmembers et het
        exact ⟨⟨fnc, hecEq ▸ hlc⟩, ⟨fnt, hetEq ▸ hlt⟩⟩
  · cases h

theorem resolveBag_eq_ok_of_members {integrity : IntegrityPolicy} {irPolicy : Option DecodePolicy}
    {store : ByteStore} {manifest : BagManifest} {pairs : List (MemberEntry × FunctionObj)}
    (hwf : manifest.WF) (hres : resolveMembers integrity irPolicy store manifest.members = .ok pairs) :
    resolveBag integrity irPolicy store manifest = .ok ⟨hwf, pairs, resolveMembers_map_fst hres⟩ := by
  unfold resolveBag
  simp only [hwf, ↓reduceDIte]
  split
  · rename_i herr; rw [hres] at herr; cases herr
  · rename_i ps hps; rw [hres] at hps; injection hps with heq; subst heq; rfl

theorem resolveBag_eq_error_of_members {integrity : IntegrityPolicy} {irPolicy : Option DecodePolicy}
    {store : ByteStore} {manifest : BagManifest} {err : ResolveError}
    (hwf : manifest.WF) (hres : resolveMembers integrity irPolicy store manifest.members = .error err) :
    resolveBag integrity irPolicy store manifest = .error err := by
  unfold resolveBag
  simp only [hwf, ↓reduceDIte]
  split
  · rename_i e he; rw [hres] at he; injection he with heq; subst heq; rfl
  · rename_i ps hps; rw [hres] at hps; cases hps

theorem rawSyn_scalars_ofList {α : Type} (xs : List (Silmaril.Formats.RawSyn String α .val)) :
    (Silmaril.Formats.RawSyn.ofList xs).scalars = xs.flatMap Silmaril.Formats.RawSyn.scalars := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp [Silmaril.Formats.RawSyn.ofList, Silmaril.Formats.RawSyn.scalars, ih]

theorem rawSyn_scalars_ofEntries {α : Type} (xs : List (String × Silmaril.Formats.RawSyn String α .val)) :
    (Silmaril.Formats.RawSyn.ofEntries xs).scalars =
      xs.flatMap (fun p => p.2.scalars) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp [Silmaril.Formats.RawSyn.ofEntries, Silmaril.Formats.RawSyn.scalars, ih]

theorem drisl_links_ofList {α : Type} (xs : List (Silmaril.Formats.Cbor.Drisl.OrderedATProto α)) :
    Silmaril.Formats.Cbor.Drisl.links (.list (.ofList xs)) = xs.flatMap Silmaril.Formats.Cbor.Drisl.links := by
  simp only [Silmaril.Formats.Cbor.Drisl.links, Silmaril.Formats.RawSyn.scalars,
    rawSyn_scalars_ofList, List.filterMap_flatMap]
  rfl

theorem drisl_links_ofEntries {α : Type} (xs : List (String × Silmaril.Formats.Cbor.Drisl.OrderedATProto α)) :
    Silmaril.Formats.Cbor.Drisl.links (.map (.ofEntries xs)) =
      xs.flatMap (fun p => Silmaril.Formats.Cbor.Drisl.links p.2) := by
  simp only [Silmaril.Formats.Cbor.Drisl.links, Silmaril.Formats.RawSyn.scalars,
    rawSyn_scalars_ofEntries, List.filterMap_flatMap]

theorem mem_directLinks_iff_mem_drisl_links {Name : Type} {link : Link Name} :
    ∀ (tree : Shallow Name),
      link ∈ tree.directLinks ↔ link ∈ Silmaril.Formats.Cbor.Drisl.links (Wire.toOrdered tree)
  | .ref l => by
    simp [Shallow.directLinks, Shallow.embed, Partial.links, Tree.map, Wire.toOrdered,
      Silmaril.Formats.Cbor.Drisl.links, Silmaril.Formats.RawSyn.scalars]
  | .obj e _ | .blob e _ => e.elim
  | .i64 _ | .bytes _ | .string _ | .bool _ | .null => by
    simp [Shallow.directLinks, Shallow.embed, Partial.links, Tree.map, Wire.toOrdered,
      Silmaril.Formats.Cbor.Drisl.links, Silmaril.Formats.RawSyn.scalars]
  | .list len children => by
    simp only [Shallow.directLinks, Shallow.embed, Partial.links, Tree.map, Wire.toOrdered,
      Set.mem_ofPred_eq, drisl_links_ofList, List.mem_flatMap, List.mem_ofFn]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨Wire.toOrdered (children i), ⟨i, rfl⟩, (mem_directLinks_iff_mem_drisl_links (children i)).mp hi⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, (mem_directLinks_iff_mem_drisl_links (children i)).mpr hi⟩
  | .dict keys values => by
    simp only [Shallow.directLinks, Shallow.embed, Partial.links, Tree.map, Wire.toOrdered,
      Set.mem_ofPred_eq, drisl_links_ofEntries, List.mem_flatMap, List.mem_map, List.mem_attach,
      true_and, Subtype.exists]
    constructor
    · rintro ⟨k, hk, hmem⟩
      refine ⟨(k, Wire.toOrdered (values ⟨k, hk⟩)),
        ⟨k, (Finset.mem_sort _).mpr hk, rfl⟩,
        (mem_directLinks_iff_mem_drisl_links (values ⟨k, hk⟩)).mp hmem⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, hmem⟩
      exact ⟨k, (Finset.mem_sort _).mp hk,
        (mem_directLinks_iff_mem_drisl_links (values ⟨k, (Finset.mem_sort _).mp hk⟩)).mpr hmem⟩

/-- A depth-1 object-link store (where only `manifestCid` may point to other
object CIDs, and no other stored object has outgoing object links) has an
acyclic `Depends` graph whenever `manifestCid` does not link to itself —
independent of any cycles in the bag's logical `wires`. -/
theorem depthOne_store_depends_acyclic {store : Store Wire.Cid} {manifestCid : Wire.Cid}
    (hleaves : ∀ ⦃c tree⦄, c ≠ manifestCid → store.objects c tree →
      ∀ child, Link.obj child ∉ tree.directLinks)
    (hnoSelf : ∀ ⦃tree⦄, store.objects manifestCid tree →
      Link.obj manifestCid ∉ tree.directLinks) :
    ∀ c, ¬ _root_.Relation.TransGen (fun parent child => Depends store child parent) c c := by
  have hstep : ∀ {p ch}, Depends store ch p → p = manifestCid ∧ ch ≠ manifestCid := by
    intro p ch hdep
    obtain ⟨src, hobj, hmem⟩ := hdep
    by_cases hp : p = manifestCid
    · subst hp
      refine ⟨rfl, ?_⟩
      intro hch
      subst hch
      exact hnoSelf hobj hmem
    · exact (hleaves hp hobj ch hmem).elim
  intro c hcyc
  cases hcyc with
  | single h1 =>
    have ⟨hp, hch⟩ := hstep h1
    exact hch hp
  | tail h1 h2 =>
    rename_i mid
    have ⟨hmidEq, _⟩ := hstep h2
    have hmidNe : mid ≠ manifestCid := by
      cases h1 with
      | single h1' => exact (hstep h1').2
      | tail _ h1' => exact (hstep h1').2
    exact hmidNe hmidEq

end Silmaril.Proofs.Formats.Dasl.FunctionBag
