module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule.Preparation

open Silmaril.Wasm.Wax.Full Target ImportSchedule ImportSchedule.Preparation

private theorem desc_kind (remap : String → String) (d : ImportDecl) :
    (Lower.importDesc remap d).2 = Resolve.textKind (Lower.importDesc remap d).1 := by
  unfold Lower.importDesc
  cases d.kind <;> rfl

private theorem no_siblings {remap : String → String} {d : Located ImportDecl} {r : Item}
    (h : Decoded remap d r) (k : ExternKind) :
    Lower.startFields d.desc.id.desc d.desc.attributes = [] ∧
    Lower.guardedExportFields k d.desc.id.desc d.desc.attributes = .ok [] := by
  have hs : d.desc.attributes.filter (·.name == "start") = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by simp [(h.attributes a ha).1]
  have hg : d.desc.attributes.filter (fun a => a.name == "export" && a.guard.isSome) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    by_cases he : a.name = "export"
    · simp [(h.attributes a ha).2 he]
    · simp [he]
  unfold Lower.startFields Lower.guardedExportFields
  rw [hs, hg]
  exact ⟨rfl, rfl⟩

private theorem ok_bind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

private theorem entries {remap : String → String} {ds : List (Located ImportDecl)} {rs : List Item}
    (hr : List.Forall₂ (Decoded remap) ds rs)
    (f : Located ImportDecl → Except String (String × Option String × Text.ImportDesc))
    (one : ∀ d r, Decoded remap d r → f d = .ok r.entry) :
    ds.mapM f = .ok (rs.map Item.entry) := by
  induction hr with
  | nil => rfl
  | cons h _ ih => rw [List.mapM_cons, one _ _ h, ok_bind, ih]; rfl

private theorem siblings {remap : String → String} {ds : List (Located ImportDecl)} {rs : List Item}
    (hr : List.Forall₂ (Decoded remap) ds rs)
    (f : Located ImportDecl → Except String (List Text.ModuleField))
    (one : ∀ d r, Decoded remap d r → f d = .ok r.siblings) :
    ds.flatMapM f = .ok (rs.flatMap Item.siblings) := by
  induction hr with
  | nil => rfl
  | cons h _ ih => rw [List.flatMapM_cons, one _ _ h, ok_bind, ih]; rfl

private abbrev Parts := List Text.ModuleField × List Text.ModuleField

private theorem singles {remap : String → String} {ds : List (Located ImportDecl)} {rs : List Item}
    (host : String) (hr : List.Forall₂ (Decoded remap) ds rs)
    (step : Located ImportDecl → Parts → Except String (ForInStep Parts))
    (one : ∀ d r c, Decoded remap d r → step d c = .ok (.yield (c.1 ++ [r.single host], c.2)))
    (acc : Parts) :
    forIn ds acc step = .ok (acc.1 ++ ordinary host rs, acc.2) := by
  induction hr generalizing acc with
  | nil => simp [ordinary]; rfl
  | cons h _ ih =>
    simp only [List.forIn_cons, one _ _ _ h, ok_bind, ih, ordinary, List.map_cons,
      List.append_assoc, List.singleton_append]

theorem lower_block (C : Lower.FieldCtx) (st : Lower.FieldState) (loc : Loc)
    (md : Located (List UInt8)) (ds : List (Located ImportDecl)) (host : String)
    (rs : List Item) (hh : Lower.wasmName "an import module name" md.desc = .ok host)
    (hr : List.Forall₂ (Decoded C.info.remap) ds rs) :
    ∃ st', Lower.lowerFields C [⟨.importGroup md ds, loc⟩] st = .ok st' ∧
      st'.env = st.env ∧ st'.out = st.out ++
        (if C.opts.compactImports && ds.length ≥ 2 then compact host rs else ordinary host rs) := by
  simp only [Lower.lowerFields, Lower.lowerFieldsRec, Lower.lowerLocatedRec, Lower.lowerField]
  split
  · erw [entries hr, siblings hr]
    · simp only [hh, ok_bind, Bool.false_eq_true, ↓reduceIte, pure_bind,
        compact, List.append_assoc, List.singleton_append]
      exact ⟨_, rfl, rfl, rfl⟩
    · intro d r h
      obtain ⟨s, g⟩ := no_siblings h (Lower.importDesc C.info.remap d.desc).2
      simp only [Lower.inlineExportFields, h.exports, ok_bind, pure_bind, s, g, List.append_nil]
      rw [desc_kind, h.descriptor, h.localName]
      rfl
    · intro d r h
      simp only [h.externalName, ok_bind, h.localName, h.descriptor]
      rfl
  · erw [singles host hr]
    · simp only [ok_bind, Bool.false_eq_true, ↓reduceIte, pure_bind, List.nil_append, List.append_nil]
      exact ⟨_, rfl, rfl, rfl⟩
    intro d r c h
    obtain ⟨s, g⟩ := no_siblings h (Lower.importDesc C.info.remap d.desc).2
    simp only [hh, h.externalName, h.exports, ok_bind, s, g, List.append_nil]
    rw [h.descriptor, h.localName]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule.Preparation
