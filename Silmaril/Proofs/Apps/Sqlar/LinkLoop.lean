module

public import Silmaril.Apps.Sqlar.LinkLoop
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.MixedLink
import Silmaril.Proofs.Apps.Sqlar.OneLink
import Silmaril.Proofs.Apps.Sqlar.DirLoop
import Silmaril.Proofs.Apps.Sqlar.Parents
import Silmaril.Proofs.Apps.Sqlar.FlatFiles
import Silmaril.Proofs.Apps.Sqlar.Front

public section
namespace Silmaril.Proofs.Apps.Sqlar.LinkLoop
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.LinkLoop
open Silmaril.Apps.Sqlar.OneDir (phases privateDir Finalize)
open Silmaril.Apps.Sqlar.OneLink (place Progress)
open Silmaril.Apps.Sqlar.MixedLink (pending)

theorem planned {argv : List String} {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {p : Plan} (args : Accepted argv c)
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a [] = .ok p) (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (paths : ∀ n ∈ a.filter (selected c.q), Parents.Spelling n.name) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    ¬c.native ∧ ¬c.input.edit ∧ c.input.sources = [] ∧
    p.write = a.filter (selected c.q) ∧ p.edit = {} ∧ effects p = packet [] [] keys ∧
    p.lines = (if c.q.verbose then keys else []) ∧
    (∀ m ∈ p.write, ∀ t, m.content = .link t → ∀ n ∈ a, ¬n.name.startsWith (m.name ++ "/")) ∧
    Ready old p.write (phases old keys) := by
  refine ⟨?_, by simp [Call.input, op, Op.adds], by simp [Call.input, op, Op.adds],
    OneLink.loop_planned dec adm hp op live paths⟩
  intro native
  have only := native_only_list args native
  simp [op] at only

theorem selected_links {old : Cache} {ms : Archive} {l : OneDir.Phases} (h : Ready old ms l) :
    links old (ms.map Member.name) = (ms.filter fun m => m.content matches .link _).map Member.name := by
  rw [links, List.filter_map]
  congr 1
  apply List.filter_congr
  intro m hm
  obtain ⟨_, src⟩ := h.cached m hm
  cases hc : m.content <;> simp [FlatFiles.linkKey, src, hc]

theorem stop_at (old : Cache) (fs : Vfs) (before after : List String) (k : String) (s : Progress)
    (first : k ∉ before) :
    loop old (some (k, s)) (before ++ k :: after) fs = place old (loop old none before fs) k s := by
  induction before generalizing fs with
  | nil => simp [loop]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at first
    simp only [List.cons_append, loop, ite_eq_right (Ne.symm first.1), ih _ first.2]

private theorem off (old : Cache) (fs : Vfs) {k x : String} (s : Progress) (ne : x ≠ k) :
    place old fs k s x = fs x := by
  cases h : old k with
  | none => simp [place, h]
  | some src =>
    obtain ⟨mode, time, content, packed⟩ := src
    cases content <;> simp [place, h, ne]

private theorem placed (old : Cache) (ks : List String) (unique : ks.Nodup) (fs : Vfs) (x : String) :
    loop old none ks fs x = if x ∈ ks then place old fs x .installed x else fs x := by
  induction ks generalizing fs with
  | nil => simp [loop]
  | cons k ks ih =>
    obtain ⟨absent, once⟩ := List.nodup_cons.mp unique
    rw [loop, ih once]
    by_cases eq : x = k
    · simp [eq, absent]
    have stay := off old fs .installed eq
    simp only [List.mem_cons, eq, false_or, stay]
    by_cases hit : x ∈ ks
    · rw [ite_eq_left hit, ite_eq_left hit]
      generalize he : place old fs k .installed = w at stay ⊢
      cases h : old x with
      | none => simp [place, h, stay]
      | some src =>
        obtain ⟨mode, time, content, packed⟩ := src
        cases content <;> simp [place, h, stay]
    · simp [hit]

private theorem member {old : Cache} {ms : Archive} {l : OneDir.Phases} (h : Ready old ms l)
    {k : String} (hit : k ∈ links old (ms.map Member.name)) :
    ∃ m ∈ ms, ∃ t, m.name = k ∧ m.content = .link t := by
  obtain ⟨key, tag⟩ := List.mem_filter.mp hit
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp key
  obtain ⟨_, src⟩ := h.cached m hm
  cases hc : m.content with
  | link t => exact ⟨m, hm, t, rfl, hc⟩
  | directory | file _ => simp [FlatFiles.linkKey, src, hc] at tag

theorem initial {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Ready old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (fresh : Fresh fs p.write) (x : String) :
    let keys := p.write.map Member.name
    prior old fs keys x = if x ∈ links old keys then none else pending fs p.write (phases old keys) x := by
  have once := h.once.2.1
  rw [h.order, List.nodup_append, h.files] at once
  simpa only [prior, DirLoop.written, h.files] using
    OneLink.staged hp fs fresh h.cached h.mkdir h.selected once.1 x

/-- Every completed sublist installs precisely its own keys. -/
private theorem completed {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Ready old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (fresh : Fresh fs p.write) {ks : List String}
    (sub : ks.Sublist (links old (p.write.map Member.name))) (x : String) :
    let w := prior old fs (p.write.map Member.name)
    loop old none ks w x = if x ∈ ks then install fs p.write x else w x := by
  have once := h.once.2.1
  rw [h.order, List.nodup_append] at once
  dsimp only
  rw [placed old ks (sub.nodup once.2.1)]
  by_cases hit : x ∈ ks
  · have here := sub.subset hit
    obtain ⟨m, hm, t, rfl, link⟩ := member h here
    obtain ⟨_, src⟩ := h.cached m hm
    have empty := initial hp h fs fresh m.name
    simp only [here, ↓reduceIte] at empty
    simp [hit, place, src, link, empty, OneFile.step, Member.node, install_member hp fs hm]
  · simp [hit]

theorem handoff {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Ready old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (fresh : Fresh fs p.write) :
    let keys := p.write.map Member.name
    loop old none (links old keys) (prior old fs keys) = pending fs p.write (phases old keys) := by
  dsimp only
  funext x
  rw [completed hp h fs fresh (.refl _), initial hp h fs fresh]
  by_cases hit : x ∈ links old (p.write.map Member.name)
  · obtain ⟨m, hm, t, rfl, link⟩ := member h hit
    simp [hit, pending, h.selected m hm, link]
  · simp [hit]

theorem interrupted {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Ready old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top)
    {before after : List String} {k : String} (s : Progress) (dirs : Option (String × Finalize))
    (split : links old (p.write.map Member.name) = before ++ k :: after) :
    let keys := p.write.map Member.name
    let w := prior old fs keys
    let result := run old fs reserved keys (some (k, s)) dirs
    result = place old (loop old none before w) k s ∧
    (∀ x ∈ before, result x = install fs p.write x) ∧
    (∃ m ∈ p.write, ∃ t, m.name = k ∧ m.content = .link t ∧ result k = visible m t s) ∧
    (∀ x ∈ after, result x = none) ∧
    (∀ x, x ∉ links old keys → result x = w x) ∧
    (∀ n ∈ p.write, n.isFile → result n.name = w n.name ∧ result n.name = some n.node) ∧
    (∀ x ∈ (phases old keys).mkdir, result x = some privateDir) := by
  let keys := p.write.map Member.name
  let w := prior old fs keys
  let prev := loop old none before w
  let result := run old fs reserved keys (some (k, s)) dirs
  have unique := h.once.2.1
  rw [h.order, List.nodup_append] at unique
  have once := unique.2.1
  rw [split, List.nodup_append, List.nodup_cons] at once
  have first : k ∉ before := by grind
  have hit : k ∈ links old keys := by rw [split]; simp
  have effect : result = place old prev k s := by
    simp only [result, run, keys, free, Option.isSome_some, ↓reduceIte, split]
    exact stop_at old w before after k s first
  have stay (x) (ne : x ≠ k) : result x = prev x := by rw [effect, off _ _ _ ne]
  have start (x) : w x = if x ∈ links old keys then none else pending fs p.write (phases old keys) x :=
    initial hp h fs fresh x
  have done (x) : prev x = if x ∈ before then install fs p.write x else w x :=
    completed hp h fs fresh (by rw [split]; exact List.sublist_append_left ..) x
  have other (x) (skip : x ∉ links old keys) : result x = w x := by
    rw [split] at skip
    rw [stay x (by grind), done, ite_eq_right (by grind)]
  refine ⟨effect, ?_, ?_, ?_, other, ?_, ?_⟩
  · intro x hx
    change result x = _
    rw [stay x (by grind), done, ite_eq_left hx]
  · obtain ⟨m, hm, t, eq, link⟩ := member h hit
    obtain ⟨_, src⟩ := h.cached m hm
    rw [eq, link] at src
    refine ⟨m, hm, t, eq, link, ?_⟩
    have empty : prev k = none := by simp [done, first, start, hit]
    change result k = _
    rw [effect]
    cases s <;> simp [place, src, empty, OneFile.step, visible, Member.node, link]
  · intro x hx
    have here : x ∈ links old keys := by rw [split]; simp [hx]
    change result x = _
    rw [stay x (by grind), done, ite_eq_right (by grind), start, ite_eq_left here]
  · intro n hn file
    obtain ⟨_, src⟩ := h.cached n hn
    cases hc : n.content <;> simp [Member.isFile, hc] at file
    have skip : n.name ∉ links old keys := by simp [links, FlatFiles.linkKey, src, hc]
    have nd : n.name ∉ (phases old keys).finalize := by rw [h.selected n hn]; simp [hc]
    refine ⟨other _ skip, ?_⟩
    change result n.name = _
    rw [other _ skip, start, ite_eq_right skip, pending, ite_eq_right nd, install_member hp fs hn]
  · intro x mk
    obtain ⟨reach, why⟩ := (h.mkdir x).mp mk
    have skip : x ∉ links old keys := by
      intro bad
      obtain ⟨n, hn, t, rfl, link⟩ := member h bad
      rcases why with no | dir
      · exact no (List.mem_map.mpr ⟨n, hn, rfl⟩)
      · simp [h.selected n hn, link] at dir
    change result x = _
    rw [other _ skip, start, ite_eq_right skip]
    rcases why with no | dir
    · have miss : (p.write.find? fun n => n.name == x) = none := by
        simpa [List.find?_eq_none] using no
      simp [pending, install, reach, miss, privateDir]
    · simp [pending, keys, dir]

theorem directory_stop {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Ready old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top)
    {before after : List String} {k : String} (s : Finalize)
    (split : (phases old (p.write.map Member.name)).finalize = before ++ k :: after) :
    let keys := p.write.map Member.name
    let w := loop old none (links old keys) (prior old fs keys)
    let result := run old fs reserved keys none (some (k, s))
    (∀ x ∈ before, result x = install fs p.write x) ∧
    (∃ d ∈ p.write, d.name = k ∧ d.content = .directory ∧ result k = some (DirLoop.visible d s)) ∧
    (∀ x ∈ after, result x = w x ∧ result x = some privateDir) ∧
    (∀ x, x ∉ (phases old keys).finalize → result x = w x ∧ result x = install fs p.write x) := by
  obtain ⟨d, hd, eq, dir, _, dc⟩ := MixedLink.binding h.cached h.selected (k := k) (by simp [split])
  have start (x) (hit : x ∈ (phases old (p.write.map Member.name)).finalize) :
      pending fs p.write (phases old (p.write.map Member.name)) x = some privateDir := by simp [pending, hit]
  obtain ⟨done, atKey, later, other⟩ :=
    DirLoop.prefix_result s split h.once.2.2 dir dc start (MixedLink.target hp h.cached h.selected fs)
  simp only [run, free, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, handoff hp h fs fresh]
  exact ⟨done, ⟨d, hd, eq, dir, atKey⟩, later, other⟩

theorem success {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Ready old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top) :
    run old fs reserved (p.write.map Member.name) none none = install fs p.write := by
  simp only [run, free, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, handoff hp h fs fresh, DirLoop.all]
  funext x
  rw [Parents.finished _ _ h.once.2.2]
  exact (MixedLink.target hp h.cached h.selected fs x).symm

theorem completion {argv : List String} {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {p : Plan} (args : Accepted argv c)
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a [] = .ok p) (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (paths : ∀ n ∈ a.filter (selected c.q), Parents.Spelling n.name)
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases (Frames.cache frames) (p.write.map Member.name)).top)
    (stop : Option (String × Progress)) (dirs : Option (String × Finalize))
    (reply : Option UInt32) (err : Option Nat) (faithful : reply = some 0 → stop = none ∧ dirs = none) :
    let state := run (Frames.cache frames) fs reserved (p.write.map Member.name) stop dirs
    let r := FlatFiles.report state p reply err
    r.fs = state ∧ (stop ≠ none ∨ dirs ≠ none → r.status = 1 ∧ r.out = .empty) ∧
    (stop = none → dirs = none → r.fs = install fs p.write) ∧
    (r.status = 0 → r.fs = install fs p.write ∧ r.out = stdout p) := by
  let old := Frames.cache frames
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := planned args dec adm hp op live paths
  let state := run old fs reserved (p.write.map Member.name) stop dirs
  obtain ⟨same, ok, failed, output⟩ := FlatFiles.completion state p reply err
  have done (linksOk : stop = none) (dirsOk : dirs = none) :
      (FlatFiles.report state p reply err).fs = install fs p.write := by
    rw [same]
    unfold state
    rw [linksOk, dirsOk, success hp h fs reserved fresh free]
  refine ⟨same, fun bad => failed (by grind), done, ?_⟩
  intro zero
  obtain ⟨clean, rfl⟩ := ok.mp zero
  exact ⟨done (faithful clean).1 (faithful clean).2, output clean⟩

theorem no_links (old : Cache) (fs : Vfs) (reserved keys : List String)
    (empty : links old keys = []) (dirs : Option (String × Finalize)) :
    run old fs reserved keys none dirs = DirLoop.run old fs reserved keys dirs := by
  simp [run, DirLoop.run, loop, prior, DirLoop.written, OneLink.partition, empty]

theorem singleton (old : Cache) (fs : Vfs) (reserved keys : List String)
    {k : String} (one : links old keys = [k]) (s : Progress) (dirs : Option (String × Finalize)) :
    let stop := match s with | .installed => none | _ => some (k, s)
    run old fs reserved keys stop dirs = MixedLink.run old fs reserved keys s dirs := by
  by_cases free : FlatFiles.free fs reserved (phases old keys).top <;>
    cases s <;> simp [run, MixedLink.run, OneLink.run, free, loop, prior, OneLink.prior,
      DirLoop.written, OneLink.partition, one]

end Silmaril.Proofs.Apps.Sqlar.LinkLoop
