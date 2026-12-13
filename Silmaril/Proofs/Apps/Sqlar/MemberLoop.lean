module

public import Silmaril.Apps.Sqlar.MemberLoop
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Put
import Silmaril.Proofs.Apps.Sqlar.FlatFiles
import Silmaril.Proofs.Apps.Sqlar.OneDir
import Silmaril.Proofs.Apps.Sqlar.LinkLoop
import Silmaril.Proofs.Apps.Sqlar.MkdirLoop

public section
namespace Silmaril.Proofs.Apps.Sqlar.MemberLoop
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.MemberLoop
open Silmaril.Apps.Sqlar.OneDir (phases file mkdir privateDir isDir)

theorem planned {argv : List String} {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {p : Plan} (args : Accepted argv c)
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a [] = .ok p) (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (paths : ∀ n ∈ a.filter (selected c.q), Parents.Spelling n.name) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    let ks := order old keys
    LinkLoop.Ready old p.write (phases old keys) ∧ ks.Nodup ∧
    effects p = packet [] [] keys ∧ FlatFiles.order old keys = ks ++ LinkLoop.links old keys ∧
    ks = ((a.filter (selected c.q)).filter fun m => !(m.content matches .link _)).map Member.name := by
  obtain ⟨_, _, _, write, _, pkt, _, _, h⟩ := LinkLoop.planned args dec adm hp op live paths
  have tree := ((plan_iff ..).mp hp).1
  have sub : p.write.Sublist a := write ▸ List.filter_sublist
  refine ⟨h, List.filter_sublist.nodup ((sub.map Member.name).nodup (tree_keys tree)), pkt, rfl, ?_⟩
  rw [← write, order, List.filter_map]
  congr 1
  apply List.filter_congr
  intro m hm
  obtain ⟨_, src⟩ := h.cached m hm
  cases hc : m.content <;> simp [FlatFiles.linkKey, src, hc]

theorem directory_visit {old : Cache} {ms : Archive} {l : OneDir.Phases}
    (h : LinkLoop.Ready old ms l) {m : Member} (hm : m ∈ ms) (dir : m.content = .directory)
    (s : OneFile.Progress) (fs : Vfs) :
    m.name ∈ order old (ms.map Member.name) ∧ file old s fs m.name = fs := by
  obtain ⟨_, src⟩ := h.cached m hm
  have key : m.name ∈ ms.map Member.name := List.mem_map.mpr ⟨m, hm, rfl⟩
  simp [order, key, FlatFiles.linkKey, file, src, dir]

/-- Directory iterations can be erased from a completed fold. -/
private theorem files_only (old : Cache) (ks : List String) (fs : Vfs) :
    ks.foldl (file old .installed) fs =
      (ks.filter fun k => !isDir old k).foldl (file old .installed) fs := by
  induction ks generalizing fs with
  | nil => rfl
  | cons k ks ih =>
    by_cases dir : isDir old k
    · have skip : file old .installed fs k = fs := by
        cases src : old k with
        | none => simp [isDir, src] at dir
        | some v =>
          obtain ⟨mode, time, content, packed⟩ := v
          cases content <;> simp_all [isDir, file]
      simp [dir, skip, ih]
    · simp [dir, ih]

theorem handoff {old : Cache} {ms : Archive}
    (h : LinkLoop.Ready old ms (phases old (ms.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs ms)
    (free : FlatFiles.free fs reserved (phases old (ms.map Member.name)).top) :
    let keys := ms.map Member.name
    (MkdirLoop.run old fs reserved keys none).bind (run old keys none) =
      .ok (LinkLoop.prior old fs keys) := by
  obtain ⟨ok, _, prior⟩ := MkdirLoop.handoff h fs reserved fresh free
  dsimp only
  rw [ok]
  simp only [Except.bind, run, Option.map_none, FlatFiles.visits, FlatFiles.visits_full,
    List.foldl_map, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [files_only, order, List.filter_filter]
  exact congrArg Except.ok prior

theorem interrupted {old : Cache} {ms : Archive}
    (h : LinkLoop.Ready old ms (phases old (ms.map Member.name)))
    (unique : (order old (ms.map Member.name)).Nodup)
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs ms)
    (free : FlatFiles.free fs reserved (phases old (ms.map Member.name)).top)
    {before after : List String} {k : String} (e : Fault)
    (split : order old (ms.map Member.name) = before ++ k :: after) :
    let keys := ms.map Member.name
    let dirs := (phases old keys).mkdir
    let made := dirs.foldl mkdir fs
    let prev := before.foldl (file old .installed) made
    let state := file old e.progress prev k
    (MkdirLoop.run old fs reserved keys none).bind (run old keys (some (k, e))) = .error state ∧
    (∀ m ∈ ms, m.isFile → m.name ∈ before → state m.name = some m.node) ∧
    (∃ m ∈ ms, m.name = k ∧
      ((m.content = .directory ∧ state = prev) ∨
       ∃ b, m.content = .file b ∧ state k = FlatFiles.visible m b e.progress)) ∧
    (∀ m ∈ ms, m.content ≠ .directory → m.name ∈ after ∨ m.name ∈ LinkLoop.links old keys →
      state m.name = none) ∧
    (∀ x ∈ dirs, state x = some privateDir) ∧
    (∀ x, x ∉ before → x ≠ k → state x = made x) := by
  let keys := ms.map Member.name
  let dirs := (phases old keys).mkdir
  let made := dirs.foldl mkdir fs
  let prev := before.foldl (file old .installed) made
  let state := file old e.progress prev k
  obtain ⟨ok, created, _⟩ := MkdirLoop.handoff h fs reserved fresh free
  have mem := (MkdirLoop.layout h).2.2
  have empty (m) (hm : m ∈ ms) (nd : m.content ≠ .directory) : made m.name = none := by
    have no : m.name ∉ dirs := fun hit => nd (((mem _).mp hit).2 m hm rfl)
    have absent := fresh m.name (List.any_eq_true.mpr ⟨m, hm, by simp⟩)
    exact (created _).trans (by rw [ite_eq_right no, absent])
  rw [split, List.nodup_append, List.nodup_cons] at unique
  have first : k ∉ before := by grind
  have hit : k ∈ order old keys := by rw [split]; simp
  obtain ⟨key, tag⟩ := List.mem_filter.mp hit
  obtain ⟨current, hc, eq⟩ := List.mem_map.mp key
  have off (x) (ne : x ≠ k) : state x = prev x := OneDir.off_file old e.progress prev ne
  have other (x) (skip : x ∉ before) (ne : x ≠ k) : state x = made x :=
    (off x ne).trans (OneDir.outside old made before skip)
  refine ⟨?_, ?_, ?_, ?_, ?_, other⟩
  · rw [ok]
    simp [Except.bind, run, FlatFiles.visits, split, FlatFiles.visits_prefix _ _ _ _ _ first, List.foldl_map]
  · intro m hm isFile seen
    obtain ⟨_, src⟩ := h.cached m hm
    cases content : m.content <;> simp [Member.isFile, content] at isFile
    rw [content] at src
    exact (off _ (fun same => first (same ▸ seen))).trans
      (OneDir.wrote content src before unique.1 seen made (empty m hm (by simp [content])))
  · obtain ⟨_, src⟩ := h.cached current hc
    refine ⟨current, hc, eq, ?_⟩
    cases content : current.content with
    | directory =>
      left
      exact ⟨rfl, by rw [← eq]; exact (directory_visit h hc content _ _).2⟩
    | link t => simp [← eq, FlatFiles.linkKey, src, content] at tag
    | file b =>
      right
      refine ⟨b, rfl, ?_⟩
      have vacant : prev current.name = none := by
        rw [show prev current.name = made current.name from OneDir.outside old made before (by rwa [eq])]
        exact empty current hc (by simp [content])
      change file old e.progress prev k k = _
      rw [← eq]
      simpa [file, src, content] using FlatFiles.at_fresh content e.progress vacant
  · intro m hm nd unvisited
    have absent : m.name ∉ before ∧ m.name ≠ k := by
      rcases unvisited with late | link
      · grind
      · have no : m.name ∉ order old keys := by
          have text := (List.mem_filter.mp link).2
          simp [order, text]
        rw [split] at no
        grind
    exact (other _ absent.1 absent.2).trans (empty m hm nd)
  · intro x hx
    have privateNode : made x = some privateDir := (created _).trans (ite_eq_left hx)
    have skip : x ∉ before.filter (fun y => !isDir old y) := by
      intro bad
      obtain ⟨seen, notDir⟩ := List.mem_filter.mp bad
      have inOrder : x ∈ order old keys := by rw [split]; simp [seen]
      obtain ⟨m, hm, same⟩ := List.mem_map.mp (List.mem_filter.mp inOrder).1
      obtain ⟨_, src⟩ := h.cached m hm
      have dir := ((mem x).mp hx).2 m hm same
      simp [← same, isDir, src, dir] at notDir
    have stay : prev x = made x := by
      unfold prev
      rw [files_only, OneDir.outside _ _ _ skip]
    change state x = _
    by_cases same : x = k
    · subst x
      have dir := ((mem k).mp hx).2 current hc eq
      have noop := (directory_visit h hc dir e.progress prev).2
      rw [eq] at noop
      simp [state, noop, stay, privateNode]
    · rw [off _ same, stay, privateNode]

theorem stopped {argv : List String} {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {p : Plan} (args : Accepted argv c)
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a [] = .ok p) (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (paths : ∀ n ∈ a.filter (selected c.q), Parents.Spelling n.name)
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases (Frames.cache frames) (p.write.map Member.name)).top)
    {before after : List String} {k : String} (e : Fault)
    (split : order (Frames.cache frames) (p.write.map Member.name) = before ++ k :: after)
    {reply : Option UInt32} (failed : reply ≠ some 0) (next : Vfs → Except Vfs Vfs) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    let made := (phases old keys).mkdir.foldl mkdir fs
    let state := file old e.progress (before.foldl (file old .installed) made) k
    let r := FlatFiles.report state p reply none
    ((MkdirLoop.run old fs reserved keys none).bind (run old keys (some (k, e)))).bind next = .error state ∧
    r.fs = state ∧ r.status = 1 ∧ r.out = .empty := by
  obtain ⟨h, unique, _⟩ := planned args dec adm hp op live paths
  have stop := (interrupted h unique fs reserved fresh free e split).1
  intro old keys made state r
  obtain ⟨same, _, status, _⟩ := FlatFiles.completion state p reply none
  exact ⟨by rw [stop]; rfl, same, status failed⟩

end Silmaril.Proofs.Apps.Sqlar.MemberLoop
