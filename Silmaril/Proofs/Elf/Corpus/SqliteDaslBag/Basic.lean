module

public import Silmaril.Elf.Corpus.SqliteDaslBag.Defs
public import Silmaril.Formats.Dasl.BasicIr.Thms
public import Silmaril.X86.BufferLeaf.IR.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteDaslBag

open Silmaril.Formats.Cbor
open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Formats.Dasl.FunctionBag.Sha256
open Silmaril.Elf.Corpus
open Silmaril.Elf.Corpus.SqliteDaslBag
open Silmaril.X86

/-! ### Helper: `Encodable` for any canonical `Wire.Cid` tag-42 value without reducing digests -/

theorem daslCid_val_length (cid : Wire.Cid) : cid.val.length = 36 := by
  have h := cid.property
  dsimp only [Drisl.CidProfile.accepts, Drisl.cidOk, Drisl.LinkRule.dasl] at h
  rcases hval : cid.val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [hval] at h
  · simp [hval] at h
  · simp [hval] at h
  · simp [hval] at h
  · rw [hval] at h
    by_cases hb0 : b0 = 1
    · subst hb0
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.mem_singleton,
        Prod.mk.injEq] at h
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, hlen32⟩⟩, hrest⟩ := h
      simp [hrest, hlen32]
    · have hfalse : Drisl.cidOk .exact .dasl (0 :: b0 :: b1 :: b2 :: b3 :: rest) = false := by
        unfold Drisl.cidOk
        split
        · rename_i codec code len rest' heq
          injection heq with _ heq2
          injection heq2 with hb0eq
          exact absurd hb0eq hb0
        · rfl
      exact absurd (hfalse.symm.trans h) (by decide)

/-- Computable structural check ensuring a `Shallow Wire.Cid` tree has no
dictionaries and satisfies CBOR length bounds without inspecting CID digest bytes. -/
def smallNoDictB : Shallow Wire.Cid → Bool
  | .ref _ => true
  | .obj e _ | .blob e _ => e.elim
  | .i64 _ | .bool _ | .null => true
  | .bytes bs => decide (bs.size < 2 ^ 64)
  | .string s => decide (s.utf8ByteSize < 2 ^ 64)
  | .list len children =>
    decide (len < 2 ^ 64) && (List.finRange len).all (fun i => smallNoDictB (children i))
  | .dict _ _ => false

theorem emitModel_encodable_ofList {xs : List (Drisl.OrderedATProto (Link Wire.Cid))}
    (h : ∀ x ∈ xs, (Drisl.emitModel Drisl.i64Cbor Wire.cidCodec true x).Encodable) :
    ListEncodable (Drisl.emitModel Drisl.i64Cbor Wire.cidCodec true (Formats.RawSyn.ofList xs)) := by
  induction xs with
  | nil => trivial
  | cons hd tl ih =>
    exact ⟨h hd List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem emitModel_canonicalItems_ofList {xs : List (Drisl.OrderedATProto (Link Wire.Cid))}
    (h : ∀ x ∈ xs, Drisl.canonicalMaps (Drisl.emitModel Drisl.i64Cbor Wire.cidCodec true x) = true) :
    Drisl.canonicalItems (Drisl.emitModel Drisl.i64Cbor Wire.cidCodec true (Formats.RawSyn.ofList xs)) = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp [Formats.RawSyn.ofList, Drisl.emitModel, Drisl.canonicalItems,
      h hd List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem canonicalModel_encodable_and_maps :
    ∀ (tree : Shallow Wire.Cid), smallNoDictB tree = true →
      (Wire.canonicalModel tree).Encodable ∧ Drisl.canonicalMaps (Wire.canonicalModel tree) = true
  | .ref (.obj cid), _ => by
    refine ⟨⟨by decide, ?_⟩, rfl⟩
    change (0 :: cid.val).length < 2 ^ 64
    rw [List.length_cons, daslCid_val_length cid]
    decide
  | .ref (.blob cid), _ => by
    refine ⟨⟨by decide, ?_⟩, rfl⟩
    change (0 :: cid.val).length < 2 ^ 64
    rw [List.length_cons, daslCid_val_length cid]
    decide
  | .obj e _, _ | .blob e _, _ => e.elim
  | .i64 bits, _ => by
    have h1 := Int64.le_toInt bits.toInt64
    have h2 := Int64.toInt_lt bits.toInt64
    unfold Wire.canonicalModel Drisl.emitModel Drisl.emitLeaf Wire.toOrdered Drisl.i64Cbor
    dsimp only
    cases hint : bits.toInt64.toInt with
    | ofNat n =>
      rw [hint] at h2
      have h2' : (n : Int) < 2 ^ 63 := h2
      refine ⟨?_, rfl⟩
      change n < 2 ^ 64
      omega
    | negSucc n =>
      rw [hint] at h1
      have h1' : -(2 ^ 63 : Int) ≤ -(↑n + 1 : Int) := h1
      refine ⟨?_, rfl⟩
      change n < 2 ^ 64
      omega
  | .bytes bs, h => by
    refine ⟨?_, rfl⟩
    have hlt : bs.size < 2 ^ 64 := of_decide_eq_true h
    change bs.data.toList.length < 2 ^ 64
    rw [Array.length_toList]
    exact hlt
  | .string s, h => by
    refine ⟨?_, rfl⟩
    have hlt : s.utf8ByteSize < 2 ^ 64 := of_decide_eq_true h
    change s.toUTF8.data.toList.length < 2 ^ 64
    rw [Array.length_toList]
    exact hlt
  | .bool b, _ => by
    cases b
    · exact ⟨by change 20 < 24 ∨ (32 ≤ 20 ∧ 20 < 256); decide, rfl⟩
    · exact ⟨by change 21 < 24 ∨ (32 ≤ 21 ∧ 21 < 256); decide, rfl⟩
  | .null, _ => ⟨by change 22 < 24 ∨ (32 ≤ 22 ∧ 22 < 256); decide, rfl⟩
  | .list len children, h => by
    simp only [smallNoDictB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨hlen, hch⟩ := h
    unfold Wire.canonicalModel Drisl.emitModel Wire.toOrdered
    have hlenEmit : (Drisl.emitModel (index := .arr) Drisl.i64Cbor Wire.cidCodec true
        (Formats.RawSyn.ofList (List.ofFn fun i => Wire.toOrdered (children i)))).length = len := by
      have haux : ∀ (xs : List (Drisl.OrderedATProto (Link Wire.Cid))),
          (Drisl.emitModel (index := .arr) Drisl.i64Cbor Wire.cidCodec true (Formats.RawSyn.ofList xs)).length = xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons hd tl ih => simp [Formats.RawSyn.ofList, Drisl.emitModel, ih]
      rw [haux, List.length_ofFn]
    refine ⟨⟨?_, emitModel_encodable_ofList ?_⟩, ?_⟩
    · rw [hlenEmit]; exact hlen
    · intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (canonicalModel_encodable_and_maps (children i) (hch i (List.mem_finRange i))).1
    · change Drisl.canonicalItems _ = true
      apply emitModel_canonicalItems_ofList
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact (canonicalModel_encodable_and_maps (children i) (hch i (List.mem_finRange i))).2
  | .dict _ _, h => by simp [smallNoDictB] at h

/-! ### 1. Wire round-trips for SQLite `-Og` leaf pair and bag manifest -/

theorem threadsafeObj_wf : threadsafeObj.WF := by decide +kernel
theorem get4Obj_wf : get4Obj.WF := by decide +kernel

theorem threadsafeWire_pair :
    threadsafeObj.wireEncode? = some threadsafeWire ∧
      Wire.parse? threadsafeWire = some threadsafeObj.toDasl := by
  have hlinks : Drisl.links (Wire.toOrdered threadsafeObj.toDasl) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered threadsafeObj.toDasl), Wire.ValidLink l := by
    simp [hlinks]
  have hbound : (Wire.canonicalModel threadsafeObj.toDasl).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact wire_canonical_pair _ hvalid hbound rfl

theorem get4Wire_pair :
    get4Obj.wireEncode? = some get4Wire ∧
      Wire.parse? get4Wire = some get4Obj.toDasl := by
  have hlinks : Drisl.links (Wire.toOrdered get4Obj.toDasl) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered get4Obj.toDasl), Wire.ValidLink l := by
    simp [hlinks]
  have hbound : (Wire.canonicalModel get4Obj.toDasl).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact wire_canonical_pair _ hvalid hbound rfl

theorem ogLeafPairBag_wf : ogLeafPairBag.WF := by
  unfold BagManifest.WF
  refine ⟨by decide, ?_, by decide, ?_, by decide, by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · show SqliteTranslationRecord.provenance.validDigest
    decide
  · intro entry hentry
    simp only [ogLeafPairBag, List.mem_cons, List.not_mem_nil, or_false] at hentry
    rcases hentry with rfl | rfl
    · exact ⟨by decide +kernel, rfl⟩
    · exact ⟨by decide +kernel, rfl⟩
  · show (["sqlite3Get4byte", "sqlite3_threadsafe"]).IsChain (· < ·)
    refine .cons_cons ?_ (.singleton _)
    rw [String.lt_iff_toList_lt]
    exact List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons
      (List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide))))))))
  · intro e he
    simp only [ogLeafPairBag, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨by decide, by decide, by decide +kernel, _, List.mem_cons_self, rfl, rfl⟩
    · exact ⟨by decide, by decide, by decide +kernel, _,
        List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
  · intro r hr
    cases hr

/-- Structural check that every link in a `Shallow Wire.Cid` tree satisfies `Wire.ValidLink`,
without unfolding CID digests when checking link validity. -/
def allLinksValidB : Shallow Wire.Cid → Bool
  | .ref (.obj cid) => decide (Wire.IsObjectCid cid)
  | .ref (.blob cid) => decide (Wire.IsRawCid cid)
  | .obj e _ | .blob e _ => e.elim
  | .i64 _ | .bytes _ | .string _ | .bool _ | .null => true
  | .list len children => (List.finRange len).all (fun i => allLinksValidB (children i))
  | .dict _ _ => false

theorem allLinksValidB_sound :
    ∀ (tree : Shallow Wire.Cid), allLinksValidB tree = true →
      ∀ l ∈ tree.directLinks, Wire.ValidLink l
  | .ref (.obj cid), h, l, hl => by
    simp only [Shallow.directLinks, Shallow.embed, Partial.links, Formats.Dasl.Tree.map,
      Set.mem_singleton_iff, id_eq] at hl
    subst hl
    exact of_decide_eq_true (p := Wire.IsObjectCid cid) h
  | .ref (.blob cid), h, l, hl => by
    simp only [Shallow.directLinks, Shallow.embed, Partial.links, Formats.Dasl.Tree.map,
      Set.mem_singleton_iff, id_eq] at hl
    subst hl
    exact of_decide_eq_true (p := Wire.IsRawCid cid) h
  | .obj e _, _, _, _ | .blob e _, _, _, _ => e.elim
  | .i64 _, _, _, hl | .bytes _, _, _, hl | .string _, _, _, hl | .bool _, _, _, hl | .null, _, _, hl => by
    simp [Shallow.directLinks, Shallow.embed, Partial.links, Formats.Dasl.Tree.map] at hl
  | .list len children, h, l, hl => by
    simp only [allLinksValidB, List.all_eq_true] at h
    simp only [Shallow.directLinks, Shallow.embed, Partial.links, Formats.Dasl.Tree.map,
      Set.mem_ofPred_eq] at hl
    obtain ⟨i, hi⟩ := hl
    exact allLinksValidB_sound (children i) (h i (List.mem_finRange i)) l hi
  | .dict _ _, h, _, _ => by simp [allLinksValidB] at h

/-- Canonical DRISL wire round-trip for `ogLeafPairBag`, proved without
reducing SHA-256 digests in the kernel by using `canonicalModel_encodable_and_maps`
and `allLinksValidB_sound`. -/
theorem ogLeafPairBag_wire_roundtrip :
    BagManifest.wireDecode? ogLeafPairBagWire = some ogLeafPairBag := by
  have hsmall : smallNoDictB ogLeafPairBag.toDasl = true := by decide +kernel
  have ⟨hbound, hord⟩ := canonicalModel_encodable_and_maps ogLeafPairBag.toDasl hsmall
  have hvalB : allLinksValidB ogLeafPairBag.toDasl = true := by decide +kernel
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered ogLeafPairBag.toDasl), Wire.ValidLink l :=
    fun l hl => allLinksValidB_sound ogLeafPairBag.toDasl hvalB l
      ((mem_directLinks_iff_mem_drisl_links _).mpr hl)
  exact bagManifest_wire_roundtrip (wire_canonical_pair _ hvalid hbound hord).1

theorem threadsafeIr_strict_ok :
    decodeIr .strict threadsafeIrEnv = .ok (.scalarExpr threadsafeExpr) := rfl

theorem get4Ir_strict_ok :
    decodeIr .strict get4IrEnv = .ok (.scalarExpr get4Expr) := rfl

theorem ogLeafPair_cids_distinct : (get4Cid.val == threadsafeCid.val) = false := by
  decide +kernel

/-- Full SHA-256 content-addressed resolution of `ogLeafPairBag` under strict IR checking. -/
theorem ogLeafPairBag_resolves_strict :
    ∃ rb, resolveBag integrityPolicy (some .strict) ogLeafPairStore ogLeafPairBag = .ok rb ∧
      rb.lookup get4Id = some get4Obj ∧ rb.lookup threadsafeId = some threadsafeObj := by
  have hget4 : resolveMember integrityPolicy (some .strict) ogLeafPairStore
      ⟨get4Id, get4Obj.funcType, get4Cid⟩ = .ok get4Obj := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid get4Cid := rfl
    have hst : ogLeafPairStore get4Cid = some get4Wire := by simp [ogLeafPairStore, storeOfList]
    have hint : integrityPolicy.check get4Cid get4Wire = true := by
      simp [integrityPolicy, IntegrityPolicy.check, get4Cid]
    have hwf : get4Obj.check = true := (functionObj_check_iff get4Obj).mpr get4Obj_wf
    have hid : get4Obj.id = get4Id := rfl
    have henv : get4Obj.impl.envelope? = some get4IrEnv := rfl
    simp [hobj, hst, hint, get4Wire_pair.2, functionObj_dasl_roundtrip, hwf, hid, henv,
      get4Ir_strict_ok]
  have hts : resolveMember integrityPolicy (some .strict) ogLeafPairStore
      ⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩ = .ok threadsafeObj := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid threadsafeCid := rfl
    have hst : ogLeafPairStore threadsafeCid = some threadsafeWire := by
      simp [ogLeafPairStore, storeOfList, List.find?, ogLeafPair_cids_distinct]
    have hint : integrityPolicy.check threadsafeCid threadsafeWire = true := by
      simp [integrityPolicy, IntegrityPolicy.check, threadsafeCid]
    have hwf : threadsafeObj.check = true := (functionObj_check_iff threadsafeObj).mpr threadsafeObj_wf
    have hid : threadsafeObj.id = threadsafeId := rfl
    have henv : threadsafeObj.impl.envelope? = some threadsafeIrEnv := rfl
    simp [hobj, hst, hint, threadsafeWire_pair.2, functionObj_dasl_roundtrip, hwf, hid, henv,
      threadsafeIr_strict_ok]
  have hres : resolveMembers integrityPolicy (some .strict) ogLeafPairStore ogLeafPairBag.members =
      .ok [(⟨get4Id, get4Obj.funcType, get4Cid⟩, get4Obj),
           (⟨threadsafeId, threadsafeObj.funcType, threadsafeCid⟩, threadsafeObj)] := by
    simp [ogLeafPairBag, resolveMembers, hget4, hts]
  refine ⟨⟨ogLeafPairBag_wf, _, resolveMembers_map_fst hres⟩,
    resolveBag_eq_ok_of_members ogLeafPairBag_wf hres, ?_, ?_⟩
  · simp [ResolvedBag.lookup]
  · have hne : (get4Id == threadsafeId) = false := by decide
    simp [ResolvedBag.lookup, hne]

/-! ### 2. Wire round-trips and resolution for SQLite `computeYMD` -> `validJulianDay` bag -/

theorem validJulianDayObj_wf : validJulianDayObj.WF := by decide +kernel
theorem computeYMDObj_wf : computeYMDObj.WF := by decide +kernel

theorem validJulianDayWire_pair :
    validJulianDayObj.wireEncode? = some validJulianDayWire ∧
      Wire.parse? validJulianDayWire = some validJulianDayObj.toDasl := by
  have hlinks : Drisl.links (Wire.toOrdered validJulianDayObj.toDasl) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered validJulianDayObj.toDasl), Wire.ValidLink l := by
    simp [hlinks]
  have hbound : (Wire.canonicalModel validJulianDayObj.toDasl).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact wire_canonical_pair _ hvalid hbound rfl

theorem computeYMDWire_pair :
    computeYMDObj.wireEncode? = some computeYMDWire ∧
      Wire.parse? computeYMDWire = some computeYMDObj.toDasl := by
  have hlinks : Drisl.links (Wire.toOrdered computeYMDObj.toDasl) = [] := rfl
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered computeYMDObj.toDasl), Wire.ValidLink l := by
    simp [hlinks]
  have hbound : (Wire.canonicalModel computeYMDObj.toDasl).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value _) rfl
  exact wire_canonical_pair _ hvalid hbound rfl

theorem julianDayCallBag_wf : julianDayCallBag.WF := by
  unfold BagManifest.WF
  refine ⟨by decide, trivial, by decide, ?_, by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide⟩
  · intro entry hentry
    simp only [julianDayCallBag, List.mem_cons, List.not_mem_nil, or_false] at hentry
    rcases hentry with rfl | rfl
    · exact ⟨by decide +kernel, rfl⟩
    · exact ⟨by decide +kernel, rfl⟩
  · intro i hi
    simp only [julianDayCallBag, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact ⟨by decide, by decide, by decide +kernel⟩
  · intro e he
    simp only [julianDayCallBag, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨by decide, by decide, by decide +kernel, _, List.mem_cons_self, rfl, rfl⟩
  · intro r hr
    simp only [julianDayCallBag, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact ⟨by decide, trivial⟩

theorem julianDayCallBag_wire_roundtrip :
    BagManifest.wireDecode? julianDayCallBagWire = some julianDayCallBag := by
  have hsmall : smallNoDictB julianDayCallBag.toDasl = true := by decide +kernel
  have ⟨hbound, hord⟩ := canonicalModel_encodable_and_maps julianDayCallBag.toDasl hsmall
  have hvalB : allLinksValidB julianDayCallBag.toDasl = true := by decide +kernel
  have hvalid : ∀ l ∈ Drisl.links (Wire.toOrdered julianDayCallBag.toDasl), Wire.ValidLink l :=
    fun l hl => allLinksValidB_sound julianDayCallBag.toDasl hvalB l
      ((mem_directLinks_iff_mem_drisl_links _).mpr hl)
  exact bagManifest_wire_roundtrip (wire_canonical_pair _ hvalid hbound hord).1

theorem validJulianDayIr_strict_ok :
    decodeIr .strict validJulianDayIrEnv = .ok (.scalarCfg validJulianDayCfg) := by
  have hwf : ScalarCfg.WF ⟨[.i64], [.i32]⟩ [acyclicExt] validJulianDayCfg := by decide +kernel
  have hdec := BasicIr.dialect_roundtrip scalarCfgDialect ⟨[.i64], [.i32]⟩ [acyclicExt]
    validJulianDayCfg [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hwf
  have henv : validJulianDayIrEnv.WF := ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : validJulianDayIrEnv.dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  exact congrArg (Except.map DecodedIr.scalarCfg) hdec

theorem validJulianDayIr_allowOpaque_ok :
    decodeIr .allowOpaque validJulianDayIrEnv = .ok (.scalarCfg validJulianDayCfg) := by
  have hwf : ScalarCfg.WF ⟨[.i64], [.i32]⟩ [acyclicExt] validJulianDayCfg := by decide +kernel
  have hdec := BasicIr.dialect_roundtrip scalarCfgDialect ⟨[.i64], [.i32]⟩ [acyclicExt]
    validJulianDayCfg [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hwf
  have henv : validJulianDayIrEnv.WF := ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : validJulianDayIrEnv.dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  exact congrArg (Except.map DecodedIr.scalarCfg) hdec

theorem computeYMDIr_allowOpaque_ok :
    decodeIr .allowOpaque computeYMDIrEnv = .ok (.opaque computeYMDOpaque) := rfl

theorem computeYMDIr_strict_rejected :
    decodeIr .strict computeYMDIrEnv = .error .opaqueRejected := rfl

theorem julianDay_cids_distinct : (validJulianDayCid.val == computeYMDCid.val) = false := by
  decide +kernel

theorem julianDayCallBag_resolves_allowOpaque :
    ∃ rb, resolveBag integrityPolicy (some .allowOpaque) julianDayStore julianDayCallBag = .ok rb ∧
      rb.lookup validJulianDayId = some validJulianDayObj ∧
      rb.lookup computeYMDId = some computeYMDObj := by
  have hv : resolveMember integrityPolicy (some .allowOpaque) julianDayStore
      ⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩ = .ok validJulianDayObj := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid validJulianDayCid := rfl
    have hst : julianDayStore validJulianDayCid = some validJulianDayWire := by
      simp [julianDayStore, storeOfList]
    have hint : integrityPolicy.check validJulianDayCid validJulianDayWire = true := by
      simp [integrityPolicy, IntegrityPolicy.check, validJulianDayCid]
    have hwf : validJulianDayObj.check = true :=
      (functionObj_check_iff validJulianDayObj).mpr validJulianDayObj_wf
    have hid : validJulianDayObj.id = validJulianDayId := rfl
    have henv : validJulianDayObj.impl.envelope? = some validJulianDayIrEnv := rfl
    simp [hobj, hst, hint, validJulianDayWire_pair.2, functionObj_dasl_roundtrip, hwf, hid, henv,
      validJulianDayIr_allowOpaque_ok]
  have hc : resolveMember integrityPolicy (some .allowOpaque) julianDayStore
      ⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩ = .ok computeYMDObj := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid computeYMDCid := rfl
    have hst : julianDayStore computeYMDCid = some computeYMDWire := by
      simp [julianDayStore, storeOfList, List.find?, julianDay_cids_distinct]
    have hint : integrityPolicy.check computeYMDCid computeYMDWire = true := by
      simp [integrityPolicy, IntegrityPolicy.check, computeYMDCid]
    have hwf : computeYMDObj.check = true :=
      (functionObj_check_iff computeYMDObj).mpr computeYMDObj_wf
    have hid : computeYMDObj.id = computeYMDId := rfl
    have henv : computeYMDObj.impl.envelope? = some computeYMDIrEnv := rfl
    simp [hobj, hst, hint, computeYMDWire_pair.2, functionObj_dasl_roundtrip, hwf, hid, henv,
      computeYMDIr_allowOpaque_ok]
  have hres : resolveMembers integrityPolicy (some .allowOpaque) julianDayStore
      julianDayCallBag.members =
      .ok [(⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩, validJulianDayObj),
           (⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩, computeYMDObj)] := by
    simp [julianDayCallBag, resolveMembers, hv, hc]
  refine ⟨⟨julianDayCallBag_wf, _, resolveMembers_map_fst hres⟩,
    resolveBag_eq_ok_of_members julianDayCallBag_wf hres, ?_, ?_⟩
  · simp [ResolvedBag.lookup]
  · have hne : (validJulianDayId == computeYMDId) = false := by decide
    simp [ResolvedBag.lookup, hne]

/-- Under `.strict` IR policy, `julianDayCallBag` is honestly rejected because
`computeYMD` carries an opaque body outside its translated call window. -/
theorem julianDayCallBag_rejected_strict :
    resolveBag integrityPolicy (some .strict) julianDayStore julianDayCallBag =
      .error (.irValidationFailed computeYMDId .opaqueRejected) := by
  have hv : resolveMember integrityPolicy (some .strict) julianDayStore
      ⟨validJulianDayId, validJulianDayObj.funcType, validJulianDayCid⟩ = .ok validJulianDayObj := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid validJulianDayCid := rfl
    have hst : julianDayStore validJulianDayCid = some validJulianDayWire := by
      simp [julianDayStore, storeOfList]
    have hint : integrityPolicy.check validJulianDayCid validJulianDayWire = true := by
      simp [integrityPolicy, IntegrityPolicy.check, validJulianDayCid]
    have hwf : validJulianDayObj.check = true :=
      (functionObj_check_iff validJulianDayObj).mpr validJulianDayObj_wf
    have hid : validJulianDayObj.id = validJulianDayId := rfl
    have henv : validJulianDayObj.impl.envelope? = some validJulianDayIrEnv := rfl
    simp [hobj, hst, hint, validJulianDayWire_pair.2, functionObj_dasl_roundtrip, hwf, hid, henv,
      validJulianDayIr_strict_ok]
  have hc : resolveMember integrityPolicy (some .strict) julianDayStore
      ⟨computeYMDId, computeYMDObj.funcType, computeYMDCid⟩ =
      .error (.irValidationFailed computeYMDId .opaqueRejected) := by
    unfold resolveMember
    have hobj : Wire.IsObjectCid computeYMDCid := rfl
    have hst : julianDayStore computeYMDCid = some computeYMDWire := by
      simp [julianDayStore, storeOfList, List.find?, julianDay_cids_distinct]
    have hint : integrityPolicy.check computeYMDCid computeYMDWire = true := by
      simp [integrityPolicy, IntegrityPolicy.check, computeYMDCid]
    have hwf : computeYMDObj.check = true :=
      (functionObj_check_iff computeYMDObj).mpr computeYMDObj_wf
    have hid : computeYMDObj.id = computeYMDId := rfl
    have henv : computeYMDObj.impl.envelope? = some computeYMDIrEnv := rfl
    simp [hobj, hst, hint, computeYMDWire_pair.2, functionObj_dasl_roundtrip, hwf, hid, henv,
      computeYMDIr_strict_rejected]
  exact resolveBag_eq_error_of_members julianDayCallBag_wf
    (by simp [julianDayCallBag, resolveMembers, hv, hc])

/-! ### 3. Semantic proof bridges to existing SQLite leaf and bag theorems -/

theorem threadsafe_bytes_match_translationRecord :
    threadsafeObj.impl.bytes? = some ⟨SqliteTranslationRecord.threadsafeDecl.sourceBytes.toArray⟩ := by
  decide +kernel

theorem get4_bytes_match_translationRecord :
    get4Obj.impl.bytes? = some ⟨SqliteTranslationRecord.getDecl.sourceBytes.toArray⟩ := by
  decide +kernel

theorem threadsafe_ir_projects_to_pureLeaf :
    scalarExprToPureLeaf? threadsafeExpr = some (.literal 1#32) ∧
      ∀ xs, (PureLeaf.Canonical.Expr.literal 1#32).eval xs = 1#32 :=
  ⟨rfl, fun _ => rfl⟩

theorem get4_ir_projects_to_bufferLeaf :
    scalarExprToBufferIR? get4Expr = some (BufferLeaf.IR.recipe .get4) ∧
      BufferLeaf.IR.Implements (BufferLeaf.IR.recipe .get4) .get4 :=
  ⟨rfl, BufferLeaf.IR.recipe_sound .get4⟩

/-- Universal semantic bridge for the 3-block `scalar-cfg/v1` SSA CFG of
`validJulianDay`: for EVERY 64-bit input `x : BitVec 64`, evaluating the DASL
CFG returns `SqliteJulianDay.result x` (truncated to `i32`). -/
theorem validJulianDayCfg_eval_eq_result (x : BitVec 64) :
    validJulianDayCfg.evalPure 4 [.v64 x] =
      some (some (.v32 ((SqliteJulianDay.result x).setWidth 32))) := by
  have hiff : (x ≤ (0x1a6401072fdff : UInt64).toBitVec) ↔
      Silmaril.Formats.Sqlite.DateTime.validIJD x.toInt = true := by
    rw [Silmaril.Formats.Sqlite.DateTime.validIJD, decide_eq_true_eq,
      Silmaril.Formats.Sqlite.DateTime.maxIJD, BitVec.le_def, BitVec.toInt_eq_msb_cond]
    have hlt : x.toNat < 2 ^ 64 := x.isLt
    change x.toNat ≤ 464269060799999 ↔
      0 ≤ (if x.msb = true then (x.toNat : Int) - ↑(2 ^ 64) else (x.toNat : Int)) ∧
      (if x.msb = true then (x.toNat : Int) - ↑(2 ^ 64) else (x.toNat : Int)) ≤ 464269060799999
    cases hmsb : x.msb with
    | false =>
      have hhalf : x.toNat < 2 ^ 63 := by
        rw [BitVec.msb_eq_decide] at hmsb
        simp only [decide_eq_false_iff_not, not_le] at hmsb
        exact hmsb
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      have hhalf : 2 ^ 63 ≤ x.toNat := by
        rw [BitVec.msb_eq_decide] at hmsb
        exact of_decide_eq_true hmsb
      simp only [↓reduceIte]
      omega
  have hstep : validJulianDayCfg.evalPure 4 [.v64 x] =
      if decide (x ≤ (0x1a6401072fdff : UInt64).toBitVec) = true then
        some (some (ScalarVal.v32 (1 : UInt32).toBitVec))
      else
        some (some (ScalarVal.v32 (0 : UInt32).toBitVec)) := by
    unfold ScalarCfg.evalPure ScalarCfg.evalPureFrom
    simp only [validJulianDayCfg, findBlock, bindBlockArgs, lookupVal, List.find?,
      List.length_cons, List.length_nil, beq_self_eq_true]
    rfl
  rw [hstep]
  unfold SqliteJulianDay.result
  by_cases h : x ≤ (0x1a6401072fdff : UInt64).toBitVec
  · have hv : Silmaril.Formats.Sqlite.DateTime.validIJD x.toInt = true := hiff.mp h
    simp only [decide_eq_true h, ↓reduceIte, hv]
    rfl
  · have hv : Silmaril.Formats.Sqlite.DateTime.validIJD x.toInt = false := by
      cases hval : Silmaril.Formats.Sqlite.DateTime.validIJD x.toInt with
      | false => rfl
      | true => exact absurd (hiff.mpr hval) h
    simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, hv]
    rfl

/-- Structural coherence with `SqliteJulianDay.Bag.Call.link.flatten`:
exact agreement on wires, open import port names, and ambient export port names,
and permutation agreement on inventoried `FunctionId` members. -/
theorem julianDayBag_shape_matches_flattened (slot : Nat)
    (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let flat := (SqliteJulianDay.Bag.Call.link slot tailEffects).flatten
    julianDayCallBag.toShape.members.Perm flat.members ∧
    julianDayCallBag.toShape.wires = flat.wires ∧
    julianDayCallBag.toShape.imports.map (·.cut.name) = flat.imports.map (·.cut.name) ∧
    julianDayCallBag.toShape.exports.map (·.cut.name) = flat.exports.map (·.cut.name) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · change [SqliteJulianDay.Bag.leaf, SqliteJulianDay.Bag.Call.caller].Perm
      [SqliteJulianDay.Bag.Call.caller, SqliteJulianDay.Bag.leaf]
    exact List.Perm.swap _ _ _
  · simp [julianDayCallBag, BagManifest.toShape, SqliteJulianDay.Bag.Call.link,
      Silmaril.Semantics.FunctionBag.LinkWitness.flatten,
      Silmaril.Semantics.FunctionBag.LinkWitness.remaining,
      Silmaril.Semantics.FunctionBag.LinkWitness.resolve,
      SqliteJulianDay.Bag.Call.siblings, Silmaril.Semantics.FunctionBag.Shape.append,
      SqliteJulianDay.Bag.Call.binding, SqliteJulianDay.Bag.Call.callImport,
      SqliteJulianDay.Bag.Call.errorTail, SqliteJulianDay.Bag.Call.leafIngress,
      SqliteJulianDay.Bag.leafShape, SqliteJulianDay.Bag.leafExport,
      SqliteJulianDay.Bag.Call.caller, SqliteJulianDay.Bag.leaf,
      SqliteJulianDay.Bag.Call.callSite]

end Silmaril.Proofs.Elf.Corpus.SqliteDaslBag
