module

public import Silmaril.Apps.Sqlar.Handoff
public import Silmaril.Formats.Sqlite.Sqlar.Native.Defs
import Silmaril.Formats.Sqlite.Sqlar.Native.Thms
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Frames
import Silmaril.Proofs.Apps.Sqlar.OneFile
import Silmaril.Proofs.Apps.Sqlar.Replay

public section
namespace Silmaril.Proofs.Apps.Sqlar.Handoff
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.Handoff

private theorem empty_source {c : Call} {sh sb : ByteArray} {disk : Archive}
    (op : c.q.op = .extract) (h : Frames.sources? c.input sh sb = some disk) :
    disk = [] ∧ Frames.Snapshot sh sb [] := by
  obtain ⟨fs, _, snap, blocks, _, names, _⟩ := Frames.sources_sound h
  have noRoots : c.input.sources = [] := by simp [Call.input, op, Op.adds]
  rw [noRoots] at blocks
  cases blocks
  exact ⟨by simpa using names.symm, snap⟩

theorem prepare_iff {c : Call} (op : c.q.op = .extract) (ah ab sh sb : ByteArray)
    (fs : List Frames.Frame) (a : Archive) (p : Plan) :
    prepare? c ah ab sh sb = some ⟨fs, a, p⟩ ↔
      Frames.decode? ah ab = some fs ∧ fs.mapM Frames.Frame.archived = .ok a ∧
      Frames.sources? c.input sh sb = some [] ∧ plan c.q a [] = .ok p := by
  have unwrap {α : Type} (e : Except String α) (x : α) :
      e.toOption = some x ↔ e = .ok x := by cases e <;> simp [Except.toOption]
  simp only [prepare?, bind, pure, Option.bind_eq_some_iff, unwrap, Option.some.injEq, Prepared.mk.injEq]
  constructor
  · rintro ⟨_, dec, _, adm, disk, src, _, hp, rfl, rfl, rfl⟩
    obtain ⟨rfl, _⟩ := empty_source op src
    exact ⟨dec, adm, src, hp⟩
  · rintro ⟨dec, adm, src, hp⟩
    exact ⟨fs, dec, a, adm, [], src, p, hp, rfl, rfl, rfl⟩

private theorem binding {f : Frames.Frame} {m : Member}
    (shape : Frames.Shape f.h) (size : f.packed.size = f.h.packed) (ok : f.archived = .ok m) :
    f.name = m.name ∧ f.source = source m := by
  obtain ⟨row, content⟩ := admit_preserves ok
  refine ⟨by simp [Member.name, row], ?_⟩
  rcases shape with ⟨tag, tgt, _⟩ | ⟨_, zero, _⟩
  · simp [source, row, content, Frames.Frame.source, tag, tgt]
  · have emp := ByteArray.size_eq_zero_iff.mp (size.trans zero)
    cases tgt : f.h.target <;> simp [source, row, content, Frames.Frame.source, tgt, emp]
    by_cases blob : f.h.tag = "blob" <;> simp [blob]

private theorem aligned {fs : List Frames.Frame} {a : Archive}
    (order : fs.map Frames.Frame.archived = a.map Except.ok)
    (shape : ∀ f ∈ fs, Frames.Shape f.h ∧ f.packed.size = f.h.packed) :
    fs.map Frames.Frame.name = a.map Member.name ∧ Frames.cache fs = cache a := by
  induction fs generalizing a with
  | nil =>
    have : a = [] := by simpa using order.symm
    subst a
    exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    cases a with
    | nil => simp at order
    | cons m ms =>
      obtain ⟨ok, tail⟩ := List.cons.inj order
      obtain ⟨form, size⟩ := shape f (by simp)
      obtain ⟨key, value⟩ := binding form size ok
      obtain ⟨keys, same⟩ := ih tail (fun g hg => shape g (by simp [hg]))
      refine ⟨by simp [key, keys], ?_⟩
      funext k
      by_cases hit : m.name = k
      · simp [Frames.cache, cache, key, hit, value]
      · simpa [Frames.cache, cache, key, hit] using congrFun same k

theorem planned {c : Call} {ah ab sh sb : ByteArray} {fs : List Frames.Frame} {a : Archive}
    {p : Plan} (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (ok : prepare? c ah ab sh sb = some ⟨fs, a, p⟩) :
    let chosen := a.filter (selected c.q)
    let keys := chosen.map Member.name
    Frames.Snapshot ah ab fs ∧ Frames.Snapshot sh sb [] ∧ Tree a ∧
    fs.map Frames.Frame.archived = a.map Except.ok ∧
    Receipt.names fs = (a.map Member.name).toArray ∧ Frames.cache fs = cache a ∧
    p.write = chosen ∧ p.edit = {} ∧ effects p = packet [] [] keys ∧
    p.lines = (if c.q.verbose then keys else []) ∧
    Receipt.schedule (Frames.cache fs) (p.write.map Member.name) = Receipt.schedule (cache a) keys := by
  intro chosen keys
  obtain ⟨dec, adm, src, hp⟩ := (prepare_iff op ..).mp ok
  have snap := Frames.decode_sound dec
  have ordered := OneFile.archived_order adm
  obtain ⟨names, cached⟩ := aligned ordered (by
    intro f hf
    obtain ⟨_, _, span⟩ := Frames.spans_member snap.2.2.2.1 hf
    have size := (Frames.span_sizes span).2.2.2
    obtain ⟨_, _, _, _, _, shape, _⟩ := span
    exact ⟨shape, size⟩)
  obtain ⟨tree, _, _, _, _, eq⟩ := (plan_iff ..).mp hp
  have write : p.write = chosen := by simp [eq, live, proposal, op, extracted, chosen]
  have edit : p.edit = {} := by simp [eq, live, proposal, op, edits]
  refine ⟨snap, (empty_source op src).2, tree, ordered, congrArg List.toArray names,
    cached, write, edit, ?_, ?_, ?_⟩
  · simp [effects, instructions, edit, write, keys]
  · simp [eq, live, proposal, op, extracted, keys, chosen]
  · rw [cached, write]

private theorem rows_of_projection (a : Archive)
    (small : (a.map fun m => m.row.sz.toNat).sum ≤ 16777216) :
    (Native.projection a).filterMap Native.row? = a.map Member.row := by
  induction a with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons] at small
    change (Native.columns m.row :: Native.projection ms).filterMap Native.row? = _
    simp [Native.row_inverse m (by omega), ih (by omega)]

theorem reference_iff {c : Call} {ah ab sh sb : ByteArray} {fs : List Frames.Frame}
    {a : Archive} {p : Plan} (op : c.q.op = .extract)
    (ok : prepare? c ah ab sh sb = some ⟨fs, a, p⟩) {reference : Archive} (tree : Tree reference) :
    prepare? c ah ab sh sb = some ⟨fs, reference, p⟩ ↔
      Native.projection a = Native.projection reference := by
  obtain ⟨_, _, _, hp⟩ := (prepare_iff op ..).mp ok
  have small := ((plan_iff ..).mp hp).1.2.1
  rw [ok]
  constructor
  · intro h
    exact congrArg (fun v => Native.projection v.archive) (Option.some.inj h)
  · intro h
    have rows := congrArg (List.filterMap Native.row?) h
    rw [rows_of_projection a small, rows_of_projection reference tree.2.1] at rows
    rw [archive_inj rows]

end Silmaril.Proofs.Apps.Sqlar.Handoff
