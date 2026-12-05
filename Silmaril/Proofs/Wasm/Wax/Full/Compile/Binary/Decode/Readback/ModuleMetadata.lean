module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.ModuleRoundtrip
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Metadata

@[expose] public section

/-! # Module readback with names, `target_features` and import groups

`decodeModule_outputBytes_meta` extends `decodeModule_outputBytes` (`ModuleRoundtrip`) to
outputs whose metadata has names and target features, and whose encoding groups imports,
still without code metadata: `decodeModule` reads the writer's bytes back to the payload
(type names erased), `Norm.metadata` and `Norm.encoding`, with no flags.

1. **Writer.** A successful run went through `importEntries` (`output_importEntries`), whose
   entries `es` are then a pure value (`split_pure`), and through the `name` payload
   (`nameSection_ok`). Then `Binary.output` is the header followed by the frames of the known
   sections (`writerSectionsG`), `target_features` and `name` (`output_eqS`,
   `nameSection_eq'`).
2. **Section walk.** `stepK` is one step of `decodeModule`'s loop, custom sections included;
   `RunsK` chains the known-section walk of `ModuleRoundtrip` (with the import groups of
   `es`, `runs_importsG`) with the two custom steps (`runs_tf`, `runs_name`).
3. **Checks.** The layout has `target_features` and `name` where the writer puts them
   (`placement_tail`), and `decode_of_loopC` runs the checks and the bodies after the walk.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-! ## Writer -/

theorem importGroup_pure {n : Nat} {is : List Import} {m : String} (hne : is ≠ []) (hn : n ≠ 0)
    (hl : n ≤ is.length) (hm : ∀ i ∈ is.take n, i.module = m) :
    Binary.importGroup n is = pure (m, is.take n) := by
  obtain ⟨i, is', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have him : i.module = m := hm i (by simp)
  have hlen : ((i :: is').take (n' + 1)).length = n' + 1 := by simp at hl ⊢; omega
  unfold Binary.importGroup
  simp only [List.take_succ_cons, List.head?_cons, Option.map_some, Option.getD_some] at hlen hm ⊢
  simp only [List.mem_cons, forall_eq_or_imp] at hm
  simp [hlen, him]
  intro x hx h; exact (h (hm.2 x hx)).elim

theorem split_pure {gs : List ImportGroup} {is : List Import} {es : List Binary.ImportEntry}
    (h : Split gs is es) : Binary.importEntries gs is = pure es := by
  induction h with
  | nil gs => cases gs <;> simp [Binary.importEntries]
  | alone i _ ih => rw [Binary.importEntries, ih]; simp
  | single i _ ih => rw [Binary.importEntries, ih]; simp
  | @byModule n gs is es m hne hn hl hm _ ih =>
    rw [Binary.importEntries.eq_4 _ _ _ hne, ih, importGroup_pure hne hn hl hm]
    simp only [pure_bind]
    generalize is.take n = grp
    rcases grp with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp [byModuleEntry]
    · simp [byModuleEntry]
    · simp only [byModuleEntry]; split <;> simp_all
  | @byModuleAndDesc n gs is es m d hne hn hl hm _ ih =>
    rw [Binary.importEntries.eq_5 _ _ _ hne, ih,
      importGroup_pure hne hn hl (fun i hi => (hm i hi).1)]
    have hd : ∀ i ∈ is.take n, i.desc = d := fun i hi => (hm i hi).2
    obtain ⟨i, is', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hi : i.desc = d := hd i (by simp)
    simp only [List.take_succ_cons] at hd ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at hd
    simp [hi]
    intro x hx h; exact (h (hd.2 x hx)).elim

/-- The known sections `Binary.output` writes for an output without code metadata, with the
import entries `es` and the code entries `bodies`. -/
def writerSectionsG (m : Module) (es : List Binary.ImportEntry) (bodies : List Out) :
    List (Nat × Enc Unit) :=
  opt m.types.isEmpty (1, Binary.vec Binary.recType m.types) ++
  opt m.imports.isEmpty (2, Binary.vec Binary.importEntry es) ++
  opt m.functions.isEmpty (3, Binary.vec (Binary.sIdx · "type index") m.functions) ++
  opt m.tables.isEmpty (4, Binary.vec tableEntry m.tables) ++
  opt m.memories.isEmpty (5, Binary.vec Binary.limits m.memories) ++
  opt m.tags.isEmpty (13, Binary.vec (fun t => do Binary.byte 0x00; Binary.sIdx t "type index") m.tags) ++
  opt m.globals.isEmpty (6, Binary.vec (fun g => do Binary.globalType g.type; Binary.expr g.init) m.globals) ++
  opt m.exports.isEmpty (7, Binary.vec (fun e => do
      Binary.name e.name; Binary.byte (Binary.externKindByte e.kind)
      Binary.sIdx e.index "export index") m.exports) ++
  (m.start.map fun s => (8, Binary.sIdx s "function index")).toList ++
  opt m.elem.isEmpty (9, Binary.vec Binary.elemSegment m.elem) ++
  opt m.data.isEmpty (12, Binary.u32 m.data.length "data count") ++
  opt m.code.isEmpty (10, Binary.vec (fun (o : Out) => do
      Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) bodies) ++
  opt m.data.isEmpty (11, Binary.vec Binary.dataSegment m.data)

/-- The content of the `target_features` section. -/
def tfEnc (tf : List (UInt8 × String)) : Enc Unit := do
  Binary.name "target_features"
  Binary.vec (fun (p, n) => do Binary.bytes [p]; Binary.name n) tf

/-- The `target_features` section, when there are features. -/
def tfSections (tf : List (UInt8 × String)) : List (Nat × Enc Unit) :=
  opt tf.isEmpty (0, tfEnc tf)

theorem output_eqS (m : Module) (n : Names) (tf : List (UInt8 × String)) (gs : List ImportGroup)
    (labels : Bool) (es : List Binary.ImportEntry) (himp : Binary.importEntries gs m.imports = pure es)
    (hcode : ∀ c ∈ m.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body ∧
      Binary.codeBody c = pure (bodyOut c)) :
    Binary.output ⟨m, { names := n, targetFeatures := tf }, ⟨gs, labels⟩⟩ =
      (do Binary.bytes header
          (writerSectionsG m es (m.code.map bodyOut) ++ tfSections tf).forM fun p => Binary.sect p.1 p.2
          Binary.nameSection n labels) := by
  obtain ⟨types, imports, functions, tables, memories, tags, globals, exports, start, elem, code, data⟩ := m
  simp only at hcode himp
  cases start <;>
  · simp (config := { zeta := false }) only [Binary.output, ite_jp]
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_zipIdx_pure (g := bodyOut)]
    · simp (config := { zeta := false }) only [pure_bind, List.zipIdx_map,
        List.filterMap_map, Function.comp_def, Prod.map, bodyOut_hints,
        List.find?_nil, Option.map_none, Option.getD_none, Array.toList_empty]
      simp only [Binary.hintPayloads, List.filterMap_nil, Option.map_none, filterMap_none,
        codeMetadataSection_nil, pure_bind, ite_seq, writerSectionsG, tfSections, listForM_append,
        forM_opt, listForM_nil, listForM_cons, Option.map_none, Option.map_some, Option.toList,
        bind_assoc, bind_pure_unit, header, List.append_nil, himp, Binary.customSection, tfEnc]
      rfl
    · rintro ⟨c, k⟩ hx
      obtain ⟨h1, h2, h3⟩ := hcode c (mem_of_mem_zipIdx hx)
      simp [h1, h2, h3]

theorem importEntries_nil' (gs : List ImportGroup) : Binary.importEntries gs [] = pure [] := by
  cases gs <;> simp [Binary.importEntries]

/-- A successful writer run went through its `importEntries` call. -/
theorem output_importEntries {o : Output} {s : Out} {r : Unit × Out}
    (h : (Binary.output o).run s = .ok r) :
    ∃ es, Binary.importEntries o.encoding.importGroups o.payload.imports = pure es ∧
      Split o.encoding.importGroups o.payload.imports es := by
  obtain ⟨m, md, ⟨gs, labels⟩⟩ := o
  simp only
  cases hi : m.imports.isEmpty
  · have key : ∃ s' es s'', (Binary.importEntries gs m.imports).run s' = .ok (es, s'') := by
      cases ht : m.types.isEmpty <;>
      · simp only [Binary.output, hi, ht, Bool.false_eq_true, ↓reduceIte] at h

        first
        | (obtain ⟨_, _, _, h⟩ := enc_bind_ok h
           obtain ⟨_, _, _, h⟩ := enc_bind_ok h
           obtain ⟨es, s₂, he, -⟩ := enc_bind_ok h
           exact ⟨_, _, _, he⟩)
        | (obtain ⟨_, _, _, h⟩ := enc_bind_ok h
           obtain ⟨es, s₂, he, -⟩ := enc_bind_ok h
           exact ⟨_, _, _, he⟩)
    obtain ⟨s', es, s'', he⟩ := key
    have hs := (importEntries_split gs m.imports he).2
    exact ⟨es, split_pure hs, hs⟩
  · rw [List.isEmpty_iff.mp hi, importEntries_nil']
    exact ⟨[], rfl, .nil gs⟩

/-- The content of the `name` section, with payload `no`. -/
def nameEnc (no : Out) : Enc Unit := do
  Binary.name "name"
  Binary.bytes no.bytes.toList

/-- The `name` section, framed, when its payload is not empty. -/
def nameSections (no : Out) : List (Nat × Enc Unit) :=
  opt no.bytes.isEmpty (0, nameEnc no)

theorem sub_pure {e : Enc Unit} {o : Out} (h : Binary.run e = .ok o) : Binary.sub e = pure o := by
  simp [Binary.sub, h]

theorem nameSection_eq' {n : Names} {labels : Bool} {no : Out}
    (h : Binary.run (namePayload n labels) = .ok no) :
    Binary.nameSection n labels = (nameSections no).forM fun p => Binary.sect p.1 p.2 := by
  rw [NamePayload.nameSection_eq, sub_pure h, pure_bind, nameSections]
  cases hb : no.bytes.isEmpty <;> simp [opt, Binary.customSection, nameEnc]

theorem sub_ok_run {e : Enc Unit} {s : Out} {r : Out × Out} (h : (Binary.sub e).run s = .ok r) :
    Binary.run e = .ok r.1 := by
  unfold Binary.sub at h
  cases he : Binary.run e with
  | error err => rw [he] at h; cases h
  | ok o => rw [he] at h; cases h; rfl

/-- A successful `name` section run went through its payload. -/
theorem nameSection_ok {n : Names} {labels : Bool} {s : Out} {r : Unit × Out}
    (h : (Binary.nameSection n labels).run s = .ok r) :
    ∃ no, Binary.run (namePayload n labels) = .ok no := by
  rw [NamePayload.nameSection_eq] at h
  obtain ⟨o, s₁, h₁, -⟩ := enc_bind_ok h
  exact ⟨o, sub_ok_run h₁⟩

theorem readNameData_empty :
    Silmaril.Wasm.Binary.Names.readNameData ⟨#[]⟩ = .ok { entries := [], issues := [] } := by
  rfl

theorem names_of_empty {n : Names} {labels : Bool} {no : Out}
    (h : Binary.run (namePayload n labels) = .ok no) (he : no.bytes.isEmpty = true) :
    Norm.names n labels = {} := by
  obtain ⟨r, hr, -, hn⟩ := NamePayload.readNameData_namePayload h
  have : no.bytes.toList.toArray = #[] := by
    have : no.bytes = #[] := by simpa using he
    simp [this]
  rw [this, readNameData_empty] at hr
  cases hr
  rw [← hn]; rfl

/-! ## The section walk, with custom sections -/

/-- One step of `decodeModule`'s section loop: the `k`th section. -/
def stepK (a : Acc) (x : RawSection × Nat) : Except Error Acc :=
  if x.1.id = 0 then a.custom x.2 x.1 else a.known x.1

theorem forIn_stepK : ∀ (l : List (RawSection × Nat)) (a : Acc),
    forIn l a (fun x r => if x.1.id = 0 then (do
        let y ← r.custom x.2 x.1
        pure (ForInStep.yield y)) else do
        let y ← r.known x.1
        pure (ForInStep.yield y)) = l.foldlM stepK a
  | [], _ => rfl
  | x :: l, a => by
    rw [List.forIn_cons, List.foldlM_cons]
    unfold stepK
    split
    · simp only [bind_assoc, pure_bind]
      congr 1; funext y; exact forIn_stepK l y
    · simp only [bind_assoc, pure_bind]
      congr 1; funext y; exact forIn_stepK l y

theorem foldlM_stepK_known : ∀ (r : List RawSection) (k : Nat) (a : Acc), (∀ s ∈ r, s.id ≠ 0) →
    (r.zipIdx k).foldlM stepK a = r.foldlM Acc.known a
  | [], _, _, _ => rfl
  | s :: r, k, a, h => by
    rw [List.zipIdx_cons, List.foldlM_cons, List.foldlM_cons]
    simp only [stepK, h s List.mem_cons_self, ↓reduceIte]
    congr 1; funext y
    exact foldlM_stepK_known r (k + 1) y fun s hs => h s (List.mem_cons_of_mem _ hs)

/-- `RunsK L P Q`: the loop, over sections with ids and payloads `L` from any position,
takes `P` to `Q`. -/
def RunsK (L : List (Nat × List UInt8)) (P Q : Acc → Prop) : Prop :=
  ∀ r : List RawSection, r.map idp = L → ∀ k a, P a →
    ∃ a', (r.zipIdx k).foldlM stepK a = .ok a' ∧ Q a'

theorem RunsK.ofRuns {L : List (Nat × List UInt8)} {P Q : Acc → Prop} (h : Runs L P Q)
    (h0 : ∀ x ∈ L, x.1 ≠ 0) : RunsK L P Q := by
  intro r hr k a ha
  obtain ⟨a', e, q⟩ := h r hr a ha
  refine ⟨a', ?_, q⟩
  rw [foldlM_stepK_known r k a fun s hs => ?_, e]
  have := h0 (idp s) (hr ▸ List.mem_map_of_mem hs)
  exact this

theorem RunsK.append {L₁ L₂ : List (Nat × List UInt8)} {P Q R : Acc → Prop}
    (h₁ : RunsK L₁ P Q) (h₂ : RunsK L₂ Q R) : RunsK (L₁ ++ L₂) P R := by
  intro r hr k a ha
  obtain ⟨r₁, r₂, rfl, e1, e2⟩ := List.map_eq_append_iff.mp hr
  obtain ⟨a₁, f₁, q₁⟩ := h₁ r₁ e1 k a ha
  obtain ⟨a₂, f₂, q₂⟩ := h₂ r₂ e2 (k + r₁.length) a₁ q₁
  exact ⟨a₂, by rw [List.zipIdx_append, List.foldlM_append, f₁, ok_bind, f₂], q₂⟩

theorem RunsK.nil {P Q : Acc → Prop} (h : ∀ a, P a → Q a) : RunsK [] P Q := by
  intro r hr k a ha
  rw [List.map_eq_nil_iff] at hr
  subst hr
  exact ⟨a, rfl, h a ha⟩

theorem RunsK.custom {bs : List UInt8} {P Q : Acc → Prop}
    (h : ∀ a s k, P a → s.id = 0 → s.payload = bs → ∃ a', Acc.custom a k s = .ok a' ∧ Q a') :
    RunsK [(0, bs)] P Q := by
  intro r hr k a ha
  rw [List.map_eq_singleton_iff] at hr
  obtain ⟨s, rfl, hs⟩ := hr
  simp only [idp, Prod.mk.injEq] at hs
  obtain ⟨a', e, q⟩ := h a s k ha hs.1 hs.2
  exact ⟨a', by simp [stepK, hs.1, e], q⟩

theorem RunsK.opt {c : Bool} {bs : List UInt8} {P Q : Acc → Prop}
    (hskip : c = true → ∀ a, P a → Q a)
    (hstep : c = false → ∀ a s k, P a → s.id = 0 → s.payload = bs →
      ∃ a', Acc.custom a k s = .ok a' ∧ Q a') :
    RunsK (opt c (0, bs)) P Q := by
  cases c
  · exact RunsK.custom (hstep rfl)
  · exact RunsK.nil (hskip rfl)

/-- The decoder's import groups for written entries `es`. -/
def groupsOf (es : List Binary.ImportEntry) : List ImportGroup :=
  if (es.map Norm.importGroup).all (· == .single) then [] else es.map Norm.importGroup

theorem step_importsG {M : Module} {H : List (String × Nat × ByteArray)} {dc : Option Nat}
    {B : List ByteArray} {a : Acc} {s : RawSection}
    (ha : Inv M [] H dc B 1 a) (hid : s.id = 2) (hne : CountNZ s.payload)
    {es : List Binary.ImportEntry}
    (hp : runPayload (vec importEntry "import") 2 s.payloadOffset ⟨s.payload.toArray⟩ =
      .ok (es.map fun e => (some (entryImports e, Norm.importGroup e), ([] : List Normalized),
        ([] : List Outside)))) :
    ∃ a', Acc.known a s = .ok a' ∧
      Inv { M with imports := es.flatMap entryImports } (groupsOf es) H dc B 2 a' := by
  obtain ⟨n, c, hc, hn⟩ := count_run hne
  have hany := any_ge_false ha.rank (Nat.le_refl 1)
  simp only [Acc.known, hid, sectionRank, pure_bind, hany, Bool.false_eq_true, ↓reduceIte] at hp ⊢
  simp only [hc, hp, ok_bind, beq_eq_false_iff_ne.mpr hn]
  simp
  refine ⟨_, rfl, ?_⟩
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno, -, hnr, htr⟩ := ha
  refine ⟨?_, ?_, hd, hb, hn, htf, hh, hx, by simpa using ho, by simpa using hno, by simp, hnr, htr⟩
  · simp [hm, List.flatMap_map]
  · simp [groupsOf, Function.comp_def]

theorem runs_importsG {M : Module} {H : List (String × Nat × ByteArray)} {dc : Option Nat}
    {B : List ByteArray} {gs : List ImportGroup} (is : List Import) (es : List Binary.ImportEntry)
    (hs : Split gs is es) (bs : List UInt8) (hM : M.imports = [])
    (hne : is.isEmpty = false → CountNZ bs)
    (hp : ∀ base, runPayload (vec importEntry "import") 2 base ⟨bs.toArray⟩ =
      .ok (es.map fun e => (some (entryImports e, Norm.importGroup e), ([] : List Normalized),
        ([] : List Outside)))) :
    Runs (opt is.isEmpty (2, bs)) (Inv M [] H dc B 1)
      (Inv { M with imports := is } (groupsOf es) H dc B 2) := by
  refine Runs.opt (fun hc a ha => ?_) (fun hc a s ha hid hpl => ?_)
  · have : is = [] := List.isEmpty_iff.mp hc
    subst this
    obtain rfl : es = [] := by
      cases hs with
      | nil => rfl
      | byModule _ h => exact absurd rfl h
      | byModuleAndDesc _ _ h => exact absurd rfl h
    have : { M with imports := ([] : List Import) } = M := by
      cases M; cases hM; rfl
    rw [this]; exact (by simpa [groupsOf] using ha.mono (by omega) : Inv M [] H dc B 2 a)
  · subst hpl
    have := step_importsG ha hid (hne hc) (hp _)
    rwa [split_flatMap hs] at this

/-! ### Custom sections -/

/-- The accumulator once the known sections are read, while custom sections come. -/
structure InvC (M : Module) (G : List ImportGroup) (dc : Option Nat) (B : List ByteArray)
    (N : Names) (TF : List (UInt8 × String)) (a : Acc) : Prop where
  m : a.m = M
  groups : a.groups = G
  dataCount : a.dataCount = dc
  bodies : a.bodies.map (·.2) = B
  names : a.names = N
  tf : a.targetFeatures = TF
  hints : a.hintSections = []
  extras : a.extras = []
  outside : a.outside = []
  normalized : a.normalized = []

theorem Inv.toC {M : Module} {G : List ImportGroup} {dc : Option Nat} {B : List ByteArray}
    {r : Nat} {a : Acc} (h : Inv M G [] dc B r a) :
    InvC M G dc B {} [] a ∧ a.nameRead = false ∧ a.targetFeaturesRead = false :=
  ⟨⟨h.m, h.groups, h.dataCount, h.bodies, h.names, h.tf, h.hints, h.extras, h.outside,
    h.normalized⟩, h.nameRead, h.tfRead⟩

theorem customName_of {s : RawSection} {nm : String} {bn X : List UInt8} (hn : Reads name bn nm)
    (hp : s.payload = bn ++ X) :
    customName s = .ok (nm, s.payloadOffset + bn.length, ⟨X.toArray⟩) := by
  have := hn { bytes := ⟨s.payload.toArray⟩ } X (by simp) (by simp [Cursor.rest, hp])
  unfold customName
  simp only [this]
  congr 3
  · simp
  apply ByteArray.ext
  simp only [ByteArray.data_extract]
  apply Array.ext'
  simp [hp, ByteArray.size]

theorem name_tf : ∃ bn, Emits (Binary.name "target_features") bn ∧ Reads name bn "target_features" :=
  rb_name _ (by decide)

theorem name_name : ∃ bn, Emits (Binary.name "name") bn ∧ Reads name bn "name" :=
  rb_name _ (by decide)

theorem runs_tf {M : Module} {G : List ImportGroup} {dc : Option Nat} {B : List ByteArray}
    (tf : List (UInt8 × String)) {bn bT : List UInt8} (hn : Reads name bn "target_features")
    (hr : Reads (vec (do
        let b ← readByte "feature prefix"
        return (b.toUInt8, ← name)) "feature") bT tf) :
    RunsK (opt tf.isEmpty (0, bn ++ bT))
      (fun a => InvC M G dc B {} [] a ∧ a.nameRead = false ∧ a.targetFeaturesRead = false)
      (fun a => InvC M G dc B {} tf a ∧ a.nameRead = false) := by
  refine RunsK.opt (fun hc a ha => ?_) (fun hc a s k ha hid hpl => ?_)
  · rw [List.isEmpty_iff.mp hc]; exact ⟨ha.1, ha.2.1⟩
  · obtain ⟨⟨hm, hg, hd, hb, hnm, htf, hh, hx, ho, hno⟩, hnr, htr⟩ := ha
    refine ⟨_, custom_targetFeatures a k s (customName_of hn hpl) hr, ?_, hnr⟩
    exact ⟨hm, hg, hd, hb, hnm, by simp [htf], hh, hx, ho, by simp [hno, htr]⟩

theorem runs_name {M : Module} {G : List ImportGroup} {dc : Option Nat} {B : List ByteArray}
    {TF : List (UInt8 × String)} {n : Names} {labels : Bool} {no : Out}
    (h : Binary.run (namePayload n labels) = .ok no) {bn : List UInt8} (hn : Reads name bn "name") :
    RunsK (opt no.bytes.isEmpty (0, bn ++ no.bytes.toList))
      (fun a => InvC M G dc B {} TF a ∧ a.nameRead = false)
      (InvC M G dc B (Norm.names n labels) TF) := by
  refine RunsK.opt (fun hc a ha => ?_) (fun hc a s k ha hid hpl => ?_)
  · rw [names_of_empty h hc]; exact ha.1
  · obtain ⟨⟨hm, hg, hd, hb, hnm, htf, hh, hx, ho, hno⟩, hnr⟩ := ha
    refine ⟨_, NamePayload.custom_name h a k s (customName_of hn hpl) hnr, ?_⟩
    exact ⟨hm, hg, hd, hb, rfl, htf, hh, hx, ho, hno⟩

/-! ### Placement -/

theorem zipIdx_filter_gt {α : Type} (K : List α) (k : Nat) (h : K.length ≤ k) :
    (K.zipIdx 0).filter (fun x => decide (x.2 > k)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  obtain ⟨-, h1, -⟩ := List.mem_zipIdx hx
  simp; omega

theorem zipIdx_filterMap_known (K : List (Nat × Option String × Nat)) (hK : ∀ x ∈ K, x.1 ≠ 0)
    {β : Type} (f : (Nat × Option String × Nat) × Nat → Option β)
    (hf : ∀ x, x.1.1 ≠ 0 → f x = none) : (K.zipIdx 0).filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  exact hf x (hK _ (mem_of_mem_zipIdx (x := x.1) (k := x.2) hx))

/-- The writer's layout: known sections, then `target_features` and `name` (each optional). -/
theorem placement_tail (K : List (Nat × Option String × Nat)) (hK : ∀ x ∈ K, x.1 ≠ 0)
    (c₁ c₂ : Bool) (o₁ o₂ : Nat) :
    placementIssues (K ++ (opt c₁ (0, some "target_features", o₁) ++ opt c₂ (0, some "name", o₂))) =
      [] := by
  unfold placementIssues
  cases c₁ <;> cases c₂ <;>
    simp only [opt, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
      List.zipIdx_append, List.filterMap_append] <;>
    rw [zipIdx_filterMap_known K hK _ (fun x hx => by simp [hx])] <;>
    simp [List.filter_append, zipIdx_filter_gt K _ (Nat.le_refl _), List.zipIdx_cons]

/-! ### After the walk -/

/-- The layout `decodeModule` reports for the sections `secs`. -/
def layOf (secs : List RawSection) : List (Nat × Option String × Nat) :=
  secs.map fun s =>
    (s.id, if s.id = 0 then Option.map (fun x => x.1) (customName s).toOption else none, s.offset)

theorem decode_of_loopC (bs : List UInt8) (secs : List RawSection) (hs : splitModule bs = .ok secs)
    (a : Acc) (hloop : (secs.zipIdx 0).foldlM stepK {} = .ok a)
    (M : Module) (G : List ImportGroup) (dc : Option Nat) (B : List ByteArray) (N : Names)
    (TF : List (UInt8 × String)) (hinv : InvC M G dc B N TF a)
    (hfc : M.functions.length = B.length)
    (hdc : dc = if M.data.isEmpty then none else some M.data.length)
    (codes : List Code) (hbodies : decodeBodies a {} = .ok (codes, [], []))
    (hlay : placementIssues (layOf secs) = []) :
    ∃ d, decodeModule ⟨bs.toArray⟩ = .ok d ∧ d.output.payload = { M with code := codes } ∧
      d.output.metadata = { names := N, targetFeatures := TF } ∧
      d.output.encoding = { importGroups := G } ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] := by
  obtain ⟨hm, hg, hd, hb, hn, htf, hh, hx, ho, hno⟩ := hinv
  have hlen : a.bodies.length = B.length := by rw [← hb, List.length_map]
  unfold decodeModule
  simp only [hs, ok_bind]
  rw [forIn_stepK, hloop]
  simp only [ok_bind, hm, hlen, hfc, hd, hdc]
  simp only [layOf] at hlay
  simp only [hh, List.find?_nil, hintSectionNames, List.forIn_cons, List.forIn_nil, pure_bind]
  by_cases hde : M.data.isEmpty = true
  · simp only [hde, ↓reduceIte, beq_self_eq_true, hbodies]
    exact ⟨_, rfl, rfl, by simp [hn, htf], by simp [hg], by simp [ho], by simp [hno, hlay], hx⟩
  · have hne : M.data.length ≠ 0 := by simpa using hde
    simp only [hde, ↓reduceIte, beq_self_eq_true, hbodies, Bool.false_eq_true, hne]
    exact ⟨_, rfl, rfl, by simp [hn, htf], by simp [hg], by simp [ho], by simp [hno, hlay], hx⟩

/-! ## Assembly helpers -/

theorem writerSectionsG_ids (m : Module) (es : List Binary.ImportEntry) (bodies : List Out) :
    ∀ p ∈ writerSectionsG m es bodies, p.1 ≠ 0 ∧ p.1 < 256 := by
  intro p hp
  simp only [writerSectionsG, List.mem_append] at hp
  rcases hp with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
    | (rw [mem_opt_fst h]; decide)
    | (cases hs : m.start <;> simp_all)

theorem custom_ids {c : Bool} {e : Enc Unit} : ∀ p ∈ opt c (0, e), p.1 < 256 := by
  intro p hp; rw [mem_opt_fst hp]; decide

theorem RunsK.post {L : List (Nat × List UInt8)} {P Q Q' : Acc → Prop} (h : RunsK L P Q)
    (hq : ∀ a, Q a → Q' a) : RunsK L P Q' := by
  intro r hr k a ha
  obtain ⟨a', e, q⟩ := h r hr k a ha
  exact ⟨a', e, hq a' q⟩

theorem layOf_opt {c : Bool} {bn X : List UInt8} {nm : String} (hn : Reads name bn nm)
    {r : List RawSection} (hr : r.map idp = opt c (0, bn ++ X)) :
    ∃ o, layOf r = opt c (0, some nm, o) := by
  cases c
  · simp only [opt, Bool.false_eq_true, ↓reduceIte, List.map_eq_singleton_iff] at hr
    obtain ⟨s, rfl, hs⟩ := hr
    simp only [idp, Prod.mk.injEq] at hs
    refine ⟨s.offset, ?_⟩
    simp [layOf, opt, hs.1, customName_of hn hs.2, Except.toOption]
  · simp only [opt, ↓reduceIte, List.map_eq_nil_iff] at hr
    subst hr
    exact ⟨0, rfl⟩

/-- The writer's feature vector ran: its length and names fit. -/
theorem tf_bounds {tf : List (UInt8 × String)} {s : Out} {r : Unit × Out}
    (h : (Binary.vec (fun (p, n) => do Binary.bytes [p]; Binary.name n) tf).run s = .ok r) :
    tf.length < 2 ^ 32 ∧ ∀ p ∈ tf, p.2.utf8ByteSize < 2 ^ 32 := by
  have hw := NamePayload.wrote_vec (fun (p, n) => do Binary.bytes [p]; Binary.name n)
    (fun x => [x.1] ++ NamePayload.nameBytes x.2) (fun x => True ∧ x.2.utf8ByteSize < 2 ^ 32)
    (fun x => NamePayload.wrote_bind (NamePayload.wrote_of_emits (emits_bytes [x.1]))
      (NamePayload.wrote_name x.2)) tf
  obtain ⟨⟨hl, hp⟩, -⟩ := hw s r.2 r.1 h
  exact ⟨hl, fun p hm => (hp p hm).2⟩

/-! ## Module readback with names, features and import groups -/

theorem decodeModule_outputBytes_meta (o : Output) (hf : Fits.module o.payload)
    (hmc : o.metadata.code = [])
    (hpos : ∀ g ∈ o.encoding.importGroups, groupSize g ≠ 0)
    (hcov : (o.encoding.importGroups.map groupSize).sum ≤ o.payload.imports.length)
    {b : ByteArray} (hb : Binary.outputBytes o = .ok b) :
    ∃ d, decodeModule b = .ok d ∧
      d.output.payload = { o.payload with types := o.payload.types.map Norm.recType } ∧
      d.output.metadata = Norm.metadata o ∧
      d.output.encoding = Norm.encoding o.payload.imports.length o.encoding ∧
      d.outside = [] ∧ d.normalized = [] ∧ d.extras = [] := by
  obtain ⟨m, ⟨n, tf, mc⟩, ⟨gs, labels⟩⟩ := o
  simp only at hmc hf hpos hcov ⊢
  subst hmc
  have hcf : ∀ c ∈ m.code, Binary.codeBody c = pure (bodyOut c) ∧
      ∀ x, BodyOK (x, ⟨(bodyOut c).bytes⟩) c := fun c hc =>
    code_facts c (hf.code c hc).1 (hf.code c hc).2.1 (hf.code c hc).2.2
  have hcode : ∀ c ∈ m.code, Binary.hasHints c.body = false ∧ attachHints [] c.body = .ok c.body ∧
      Binary.codeBody c = pure (bodyOut c) := fun c hc =>
    ⟨hasHints_false (hintFree_list _ (hf.code c hc).2.2), attachHints_nil _, (hcf c hc).1⟩
  -- the writer's run
  obtain ⟨r, hr, rfl⟩ : ∃ r, (Binary.output ⟨m, { names := n, targetFeatures := tf }, ⟨gs, labels⟩⟩).run {} =
      .ok ((), r) ∧ b = ⟨r.bytes⟩ := by
    simp only [Binary.outputBytes, Binary.run] at hb
    revert hb
    cases (Binary.output ⟨m, { names := n, targetFeatures := tf }, ⟨gs, labels⟩⟩).run {} with
    | error e => intro hb; cases hb
    | ok p => intro hb; cases hb; exact ⟨p.2, rfl, rfl⟩
  obtain ⟨es, himp, hsplit⟩ := output_importEntries hr
  simp only at himp hsplit
  rw [output_eqS m n tf gs labels es himp hcode] at hr
  obtain ⟨no, hno⟩ : ∃ no, Binary.run (namePayload n labels) = .ok no := by
    obtain ⟨_, _, _, h⟩ := enc_bind_ok hr
    obtain ⟨_, _, _, h⟩ := enc_bind_ok h
    exact nameSection_ok h
  rw [nameSection_eq' hno] at hr
  have hr' : (Binary.bytes header >>= fun _ =>
      (writerSectionsG m es (m.code.map bodyOut) ++ tfSections tf ++ nameSections no).forM
        fun p => Binary.sect p.1 p.2).run {} = .ok ((), r) := by
    rw [← hr, listForM_append]
  obtain ⟨qs, hq, hsplitM⟩ := splitModule_write _ (fun p hp => by
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact (writerSectionsG_ids m es _ p hp).2
    · exact custom_ids p hp
    · exact custom_ids p hp) hr'
  -- the bodies fit their `u32` sizes, since the writer succeeded
  have hbody : ∀ o ∈ m.code.map bodyOut, o.bytes.size < 2 ^ 32 := by
    intro o ho
    have hcne : m.code.isEmpty = false := by
      cases hc : m.code with
      | nil => rw [hc] at ho; cases ho
      | cons _ _ => rfl
    have hmem : (10, Binary.vec (fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) (m.code.map bodyOut)) ∈
        writerSectionsG m es (m.code.map bodyOut) ++ tfSections tf ++ nameSections no := by
      simp [writerSectionsG, opt, hcne]
    obtain ⟨y, hy⟩ := mapM_ok_mem hq _ hmem
    simp only [Binary.run] at hy
    cases hrun : (Binary.vec (fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) (m.code.map bodyOut)).run {} with
    | error e => rw [hrun] at hy; cases hy
    | ok q =>
      obtain ⟨-, s₁, -, h₂⟩ := bind_ok_left hrun
      obtain ⟨s', r', h'⟩ := forM_ok_mem h₂ o ho
      obtain ⟨_, _, h₃, -⟩ := bind_ok_left h'
      exact u32_ok h₃
  -- the features fit, since the writer succeeded
  have htfb : tf.length < 2 ^ 32 ∧ ∀ p ∈ tf, p.2.utf8ByteSize < 2 ^ 32 := by
    cases htf : tf.isEmpty
    · have hmem : (0, tfEnc tf) ∈
          writerSectionsG m es (m.code.map bodyOut) ++ tfSections tf ++ nameSections no := by
        simp [tfSections, opt, htf]
      obtain ⟨y, hy⟩ := mapM_ok_mem hq _ hmem
      simp only [Binary.run] at hy
      cases hrun : (tfEnc tf).run {} with
      | error e => rw [hrun] at hy; cases hy
      | ok q =>
        obtain ⟨-, s₁, -, h₂⟩ := bind_ok_left hrun
        exact tf_bounds h₂
    · rw [List.isEmpty_iff.mp htf]; simp
  -- each section's payload: its bytes, read back
  obtain ⟨bT, eT, rT⟩ := rb_types m.types hf.types_len hf.types
  have nT := countNZ_of_vec hf.types_len (fun t ht => ⟨_, (rb_recType t (hf.types t ht)).choose_spec.1⟩) eT
  have hImpLen : es.length < 2 ^ 32 := Nat.lt_of_le_of_lt (split_length hsplit) hf.imports_len
  have hImp : ∀ e ∈ es, Fits.importEntry e :=
    split_fits hsplit hf.imports_len fun i hi => hf.imports i hi
  obtain ⟨bI, eI, rI⟩ := rb_importSection es hImpLen hImp
  have nI : m.imports.isEmpty = false → CountNZ bI := by
    intro hne
    refine countNZ_of_vec hImpLen (fun e he => ⟨_, (rb_importEntry e (hImp e he)).choose_spec.1⟩) eI ?_
    have := split_flatMap hsplit
    cases es with
    | nil => simp at this; rw [this] at hne; cases hne
    | cons _ _ => rfl
  obtain ⟨bF, eF, rF⟩ := rb_functions m.functions hf.functions_len hf.functions
  have nF := countNZ_of_vec hf.functions_len
    (fun f hf' => ⟨_, emits_sIdx "type index" (hf.functions f hf')⟩) eF
  obtain ⟨bTb, eTb, rTb⟩ := rb_tableSection m.tables hf.tables_len hf.tables
  have nTb := countNZ_of_vec hf.tables_len
    (fun t ht => ⟨_, (rb_table t (hf.tables t ht)).choose_spec.1⟩) eTb
  have eTb' : Emits (Binary.vec tableEntry m.tables) bTb := eTb
  obtain ⟨bM, eM, rM⟩ := rb_memories m.memories hf.memories_len hf.memories
  have nM := countNZ_of_vec hf.memories_len
    (fun l hl => ⟨_, (rb_limits true l (hf.memories l hl)).choose_spec.1⟩) eM
  obtain ⟨bTg, eTg, rTg⟩ := rb_tags m.tags hf.tags_len hf.tags
  have nTg := countNZ_of_vec hf.tags_len
    (fun t ht => ⟨_, emits_seq (emits_byte 0) (emits_sIdx "type index" (hf.tags t ht))⟩) eTg
  obtain ⟨bG, eG, rG⟩ := rb_globalSection m.globals hf.globals_len hf.globals
  have nG := countNZ_of_vec hf.globals_len
    (fun g hg => ⟨_, (rb_global g (hf.globals g hg).1 (hf.globals g hg).2).choose_spec.1⟩) eG
  obtain ⟨bE, eE, rE⟩ := rb_exports m.exports hf.exports_len hf.exports
  have nE := countNZ_of_vec hf.exports_len (fun e he => ⟨_, emits_seq
    (rb_name e.name (hf.exports e he).1).choose_spec.1
    (emits_seq (emits_byte _) (emits_sIdx "export index" (hf.exports e he).2))⟩) eE
  obtain ⟨bEl, eEl, rEl⟩ := rb_elemSection m.elem hf.elem_len hf.elem
  have nEl := countNZ_of_vec hf.elem_len
    (fun e he => ⟨_, (rb_elem e (hf.elem e he)).choose_spec.1⟩) eEl
  obtain ⟨bD, eD, rD⟩ := rb_dataSection m.data hf.data_len hf.data
  have nD := countNZ_of_vec hf.data_len
    (fun d hd => ⟨_, (rb_data d (hf.data d hd)).choose_spec.1⟩) eD
  obtain ⟨bTF, eTF, rTF⟩ := rb_targetFeatures tf htfb.1 htfb.2
  obtain ⟨bnT, enT, rnT⟩ := name_tf
  obtain ⟨bnN, enN, rnN⟩ := name_name
  -- the code section
  let bodies := (m.code.map bodyOut).map fun o => o.bytes.toList
  have hbl : bodies.length < 2 ^ 32 := by simpa [bodies] using hf.code_len
  have hbs : ∀ x ∈ bodies, x.length < 2 ^ 32 := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    simpa using hbody o ho
  have eC : Emits (Binary.vec (fun (o : Out) => do
      Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList) (m.code.map bodyOut))
      (uleb bodies.length ++ bodies.flatMap (fun b => uleb b.length ++ b)) := by
    have := emits_vec_flat (f := fun (o : Out) => do
        Binary.u32 o.bytes.size "body size"; Binary.bytes o.bytes.toList)
      (g := fun (o : Out) => uleb o.bytes.size ++ o.bytes.toList)
      (by simpa using hf.code_len) fun o ho => emits_seq (emits_u32 "body size" (hbody o ho)) (emits_bytes _)
    simpa [bodies, List.flatMap_map] using this
  -- the payloads `splitModule` returns
  let PLk : List (Nat × List UInt8) :=
    opt m.types.isEmpty (1, bT) ++ opt m.imports.isEmpty (2, bI) ++
    opt m.functions.isEmpty (3, bF) ++ opt m.tables.isEmpty (4, bTb) ++
    opt m.memories.isEmpty (5, bM) ++ opt m.tags.isEmpty (13, bTg) ++
    opt m.globals.isEmpty (6, bG) ++ opt m.exports.isEmpty (7, bE) ++
    (m.start.map fun (x : Nat) => (8, sleb x)).toList ++ opt m.elem.isEmpty (9, bEl) ++
    opt m.data.isEmpty (12, uleb m.data.length) ++
    opt m.code.isEmpty (10, uleb bodies.length ++ bodies.flatMap (fun b => uleb b.length ++ b)) ++
    opt m.data.isEmpty (11, bD)
  let PT : List (Nat × List UInt8) := opt tf.isEmpty (0, bnT ++ bTF)
  let PN : List (Nat × List UInt8) := opt no.bytes.isEmpty (0, bnN ++ no.bytes.toList)
  have hqK : (writerSectionsG m es (m.code.map bodyOut)).mapM
      (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) = .ok PLk := by
    simp only [writerSectionsG, List.mapM_append, mapM_opt (run_of_emits eT), mapM_opt (run_of_emits eI),
      mapM_opt (run_of_emits eF), mapM_opt (run_of_emits eTb'), mapM_opt (run_of_emits eM),
      mapM_opt (run_of_emits eTg), mapM_opt (run_of_emits eG), mapM_opt (run_of_emits eE),
      mapM_start m.start hf.start, mapM_opt (run_of_emits eEl),
      mapM_opt (run_of_emits (emits_u32 "data count" hf.data_len)), mapM_opt (run_of_emits eC),
      mapM_opt (run_of_emits eD), ok_bind, except_pure]
    rfl
  have hqT : (tfSections tf).mapM (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok PT := mapM_opt (run_of_emits (emits_seq enT eTF))
  have hqN : (nameSections no).mapM (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) =
      .ok PN := mapM_opt (run_of_emits (emits_seq enN (emits_bytes no.bytes.toList)))
  have hq' : (writerSectionsG m es (m.code.map bodyOut) ++ tfSections tf ++ nameSections no).mapM
      (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) = .ok (PLk ++ PT ++ PN) := by
    rw [List.mapM_append, List.mapM_append, hqK, hqT, hqN]; rfl
  rw [hq'] at hq
  have hqs : PLk ++ PT ++ PN = qs := Except.ok.inj hq
  rw [← hqs] at hsplitM
  obtain ⟨rs, hrs, hrsm⟩ : ∃ rs, splitModule r.bytes.toList = .ok rs ∧ rs.map idp = PLk ++ PT ++ PN := by
    revert hsplitM
    cases splitModule r.bytes.toList with
    | error e => intro h; cases h
    | ok rs => intro h; exact ⟨rs, rfl, (Except.ok.inj h)⟩
  have h0K : ∀ x ∈ PLk, x.1 ≠ 0 := by
    intro x hx
    have h1 : x.1 ∈ (writerSectionsG m es (m.code.map bodyOut)).map (·.1) := by
      rw [← mapM_fst hqK]; exact List.mem_map_of_mem hx
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h1
    rw [← hpe]
    exact (writerSectionsG_ids m es _ p hp).1
  -- the section walk
  have hpI : ∀ base, runPayload (vec importEntry "import") 2 base ⟨bI.toArray⟩ =
      .ok (es.map fun e => (some (entryImports e, Norm.importGroup e), ([] : List Normalized),
        ([] : List Outside))) :=
    fun base => runPayload_of_readsN (readsN_of_reads rI) 2 base
  have hR := Runs.append (Runs.append (Runs.append (Runs.append (Runs.append (Runs.append
    (Runs.append (Runs.append (Runs.append (Runs.append (Runs.append (Runs.append
    (runs_types (M := {}) (G := []) (H := []) (dc := none) (B := []) m.types bT rfl nT
      fun base => runPayload_of_readsN (readsN_of_reads rT) 1 base)
    (runs_importsG m.imports es hsplit bI rfl nI hpI))
    (runs_functions m.functions bF rfl nF
      fun base => runPayload_of_readsN (readsN_of_reads rF) 3 base))
    (runs_tables m.tables bTb rfl nTb fun base => runPayload_of_readsN rTb 4 base))
    (runs_memories m.memories bM rfl nM
      fun base => runPayload_of_readsN (readsN_of_reads rM) 5 base))
    (runs_tags m.tags bTg rfl nTg fun base => runPayload_of_readsN (readsN_of_reads rTg) 13 base))
    (runs_globals m.globals bG rfl nG fun base => runPayload_of_readsN rG 6 base))
    (runs_exports m.exports bE rfl nE fun base => runPayload_of_readsN (readsN_of_reads rE) 7 base))
    (runs_start m.start (fun x => sleb x) rfl fun x base hx =>
      runPayload_of_readsN (readsN_of_reads (reads_u32_sleb _ (hf.start x hx))) 8 base))
    (runs_elem m.elem bEl rfl nEl fun base => runPayload_of_readsN rEl 9 base))
    (runs_dataCount m.data hf.data_len))
    (runs_code bodies hbl hbs))
    (runs_data m.data bD rfl nD fun base => runPayload_of_readsN rD 11 base)
  have hce : bodies.isEmpty = m.code.isEmpty := by simp [bodies]
  rw [hce] at hR
  have hRK := RunsK.append (RunsK.append (RunsK.post (RunsK.ofRuns hR h0K) fun a ha => ha.toC)
    (runs_tf tf rnT rTF)) (runs_name hno rnN)
  obtain ⟨a, hloop, hinv⟩ := hRK rs hrsm 0 {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (fun x hx => by cases hx), rfl, rfl⟩
  -- the layout
  have hlay : placementIssues (layOf rs) = [] := by
    obtain ⟨rKT, rN, hrs1, e1, eN⟩ := List.map_eq_append_iff.mp hrsm
    obtain ⟨rK, rT, hrs2, eK, eT⟩ := List.map_eq_append_iff.mp e1
    obtain ⟨o₁, l₁⟩ := layOf_opt rnT eT
    obtain ⟨o₂, l₂⟩ := layOf_opt rnN eN
    have hl : layOf rs = layOf rK ++ (layOf rT ++ layOf rN) := by
      rw [hrs1, hrs2]; simp [layOf]
    rw [hl, l₁, l₂]
    refine placement_tail _ (fun x hx => ?_) _ _ _ _
    simp only [layOf, List.mem_map] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact h0K (idp s) (eK ▸ List.mem_map_of_mem hs)
  have hbodies := decodeBodies_ok a m.code
    (forall2_of_map (g := fun c => ⟨(bodyOut c).bytes⟩) (by rw [hinv.bodies]; simp [bodies])
      fun c hc => (hcf c hc).2)
  obtain ⟨d, hd, h1, h2, h3, h4, h5, h6⟩ := decode_of_loopC r.bytes.toList rs hrs a hloop _ _ _ _ _ _
    hinv (by simp [bodies, hf.functions_code]) rfl m.code hbodies hlay
  refine ⟨d, by simpa using hd, ?_, ?_, ?_, h4, h5, h6⟩
  · rw [h1]
  · rw [h2]; simp [Norm.metadata, Norm.code, sortByIdx]
  · have hrun : (Binary.importEntries gs m.imports).run {} = .ok (es, {}) := by rw [himp]; rfl
    rw [h3]
    simp only [Norm.encoding, groupsOf, importEntries_groups hrun hpos hcov]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
