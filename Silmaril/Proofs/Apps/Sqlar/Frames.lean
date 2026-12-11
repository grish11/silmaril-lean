module

public import Silmaril.Apps.Sqlar.Frames
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Put

public section
namespace Silmaril.Proofs.Apps.Sqlar.Frames
open Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.Frames Silmaril.Formats.Sqlite.Sqlar

private theorem frame_span {b : ByteArray} {pos stop : Nat} {f : Frame}
    (h : frame? b pos = some (f, stop)) : Span b pos f stop := by
  simp [frame?, guard, Option.bind_eq_some_iff] at h
  obtain ⟨lf, _, ⟨le, bound, byte⟩, _, _, _, _, _, _, ⟨shape, fits, line⟩, rfl, rfl⟩ := h
  exact ⟨lf, le, by omega, byte, line, shape, rfl, fits, rfl, rfl⟩

theorem span_sizes {b : ByteArray} {pos stop : Nat} {f : Frame}
    (h : Span b pos f stop) :
    pos < stop ∧ stop ≤ b.size ∧ f.raw.size = f.h.raw ∧ f.packed.size = f.h.packed := by
  obtain ⟨lf, _, _, _, _, _, _, _, raw, packed⟩ := h
  rw [raw, packed, ByteArray.size_extract, ByteArray.size_extract]
  omega

private theorem partition {b : ByteArray} {count pos : Nat} {fs : List Frame}
    (h : frames? b count pos = some fs) : fs.length = count ∧ Spans b pos fs := by
  induction count generalizing pos fs with
  | zero =>
    simp [frames?] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, .done⟩
  | succ n ih =>
    simp [frames?, Option.bind_eq_some_iff] at h
    obtain ⟨f, next, hf, tail, ht, rfl⟩ := h
    obtain ⟨len, spans⟩ := ih ht
    exact ⟨by simp [len], .more (frame_span hf) spans⟩

theorem decode_sound {head body : ByteArray} {fs : List Frame}
    (h : decode? head body = some fs) : Snapshot head body fs := by
  simp [decode?, guard, Option.bind_eq_some_iff] at h
  obtain ⟨count, _, env, rfl, parts, keys, size⟩ := h
  obtain ⟨len, spans⟩ := partition parts
  unfold envelope? at env
  split at env
  · rename_i eight
    simp at env
    obtain ⟨⟨hc, hb⟩, ec, eb⟩ := env
    exact ⟨⟨eight, ec.trans len.symm, eb⟩, by omega, by omega, spans, keys, size⟩
  · cases env

theorem changed_extent {head body other : ByteArray} {fs : List Frame}
    (ok : decode? head body = some fs) (diff : other.size ≠ body.size) :
    decode? head other = none := by
  cases h : decode? head other with
  | none => rfl
  | some more =>
    obtain ⟨_, _, old⟩ := (decode_sound ok).1
    obtain ⟨_, _, new⟩ := (decode_sound h).1
    exact False.elim (diff (new.symm.trans old))

private theorem disk_name {f : Frame} {compress : Bool} {m : Member}
    (h : f.disk compress = .ok m) : m.name = f.name := by
  have row := (source_binding (s := f.source) h).2
  simp [Member.name, row, Source.bindRow]

private theorem ordered {fs : List Frame} {compress : Bool} {disk : Archive}
    (h : fs.mapM (fun f => (f.disk compress).toOption) = some disk) :
    fs.map (Frame.disk compress) = disk.map Except.ok ∧
    fs.map Frame.name = disk.map Member.name := by
  induction fs generalizing disk with
  | nil => simp_all
  | cons f fs ih =>
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, ms, tail, rfl⟩ := h
    obtain ⟨records, keys⟩ := ih tail
    have ok : f.disk compress = .ok m := by cases e : f.disk compress <;> simp_all [Except.toOption]
    simp [ok, disk_name ok, records, keys]

theorem lookup {fs : List Frame} {f : Frame} (hf : f ∈ fs)
    (unique : (fs.map Frame.name).Nodup) : cache fs f.name = some f.source := by
  induction fs with
  | nil => simp at hf
  | cons x xs ih =>
    rcases List.mem_cons.mp hf with rfl | ht
    · simp [cache]
    · obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
      have ne : x.name ≠ f.name := fun eq => fresh (List.mem_map.mpr ⟨f, ht, eq.symm⟩)
      simpa [cache, ne] using ih ht rest

private theorem blocks {ks : List String} {fs : List Frame} (h : roots ks fs) :
    Blocks ks fs := by
  induction ks generalizing fs with
  | nil =>
    have : fs = [] := by simpa [roots] using h
    subst fs
    exact .done
  | cons k ks ih =>
    cases fs with
    | nil => simp [roots] at h
    | cons f fs =>
      simp only [roots, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨key, tail⟩ := h
      split at tail
      · rename_i dir
        let child := fun n : Frame => n.name.startsWith (k ++ "/")
        rw [← List.takeWhile_append_dropWhile (l := fs) (p := child)]
        refine .next key ?_ (ih tail)
        exact fun n hn => ⟨dir, List.all_eq_true.mp List.all_takeWhile n hn⟩
      · exact .next (children := []) key (by simp) (ih tail)

theorem sources_sound {i : Input} {head body : ByteArray} {disk : Archive}
    (h : sources? i head body = some disk) :
    ∃ fs, decode? head body = some fs ∧ Snapshot head body fs ∧ Blocks i.sources fs ∧
      fs.map (Frame.disk i.compress) = disk.map Except.ok ∧
      fs.map Frame.name = disk.map Member.name ∧ Cached (cache fs) i.compress disk := by
  simp [sources?, guard, Option.bind_eq_some_iff] at h
  obtain ⟨fs, dec, roots, src⟩ := h
  have snap := decode_sound dec
  obtain ⟨rows, names⟩ := ordered src
  refine ⟨fs, dec, snap, blocks roots, rows, names, ?_⟩
  intro m hm
  have inRows : Except.ok m ∈ fs.map (Frame.disk i.compress) := by
    rw [rows]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  obtain ⟨f, hf, ok⟩ := List.mem_map.mp inRows
  rw [disk_name ok]
  exact ⟨f.source, lookup hf snap.2.2.2.2.1, ok⟩

theorem spans_member {b : ByteArray} {pos : Nat} {fs : List Frame} {f : Frame}
    (hs : Spans b pos fs) (hf : f ∈ fs) : ∃ lo hi, Span b lo f hi := by
  induction hs with
  | done => simp at hf
  | more span _ ih =>
    rcases List.mem_cons.mp hf with rfl | ht
    · exact ⟨_, _, span⟩
    · exact ih ht

theorem frame_binding {b : ByteArray} {lo hi : Nat} {f : Frame} {compress : Bool} {m : Member}
    (hs : Span b lo f hi) (hm : f.disk compress = .ok m) :
    m.content = f.source.content ∧ m.row = f.source.bindRow f.name (usePacked m) ∧
    m.row.sz = f.h.size := by
  obtain ⟨content, row⟩ := source_binding (s := f.source) hm
  refine ⟨content, row, ?_⟩
  have raw := (span_sizes hs).2.2.1
  obtain ⟨_, _, _, _, _, shape, _⟩ := hs
  rw [row]
  rcases shape with ⟨tag, tgt, sz, _⟩ | ⟨_, _, ⟨tag, tgt, sz⟩ | ⟨tag, tgt, sz⟩⟩
  · simp [Frame.source, Source.bindRow, tag, tgt, raw, sz]
  · obtain ⟨t, eq⟩ := Option.isSome_iff_exists.mp tgt
    simp [Frame.source, Source.bindRow, eq, sz]
  · simp [Frame.source, Source.bindRow, tag, tgt, sz]

theorem put_span {i : Input} {q : Request} {a disk : Archive} {head body : ByteArray}
    {p : Plan} {m : Member} (src : sources? i head body = some disk)
    (hp : plan q a disk = .ok p) (hm : m ∈ p.edit.put) :
    ∃ lo hi f, Span body lo f hi ∧ m.name = f.name ∧ m.row.sz = f.h.size ∧
      m.content = f.source.content ∧ m.row = f.source.bindRow f.name (usePacked m) := by
  obtain ⟨fs, _, snap, _, rows, _⟩ := sources_sound src
  have mem : Except.ok m ∈ fs.map (Frame.disk i.compress) := by
    rw [rows]
    exact List.mem_map.mpr ⟨m, (put_source hp hm).2, rfl⟩
  obtain ⟨f, hf, ok⟩ := List.mem_map.mp mem
  obtain ⟨lo, hi, span⟩ := spans_member snap.2.2.2.1 hf
  obtain ⟨content, row, size⟩ := frame_binding span ok
  exact ⟨lo, hi, f, span, disk_name ok, size, content, row⟩

theorem sources_replay {c : Call} {a disk : Archive} {head body : ByteArray} {p : Plan}
    (op : c.q.op.adds) (src : sources? c.input head body = some disk)
    (hp : plan c.q a disk = .ok p) :
    ∃ fs, decode? head body = some fs ∧ Snapshot head body fs ∧
      fs.map Frame.name = disk.map Member.name ∧
      effects p = packet p.edit.erase (instructions p.edit.put) [] ∧
      bindings (cache fs) (instructions p.edit.put) = some (p.edit.put.map Member.row) ∧
      replay (cache fs) p.edit.erase (instructions p.edit.put) (a.map Member.row) =
        some ((p.edit.apply a).map Member.row) := by
  obtain ⟨fs, dec, snap, _, _, order, cached⟩ := sources_sound src
  exact ⟨fs, dec, snap, order, (adds_plan op hp).2.2.1, put_replay cached hp⟩

end Silmaril.Proofs.Apps.Sqlar.Frames
