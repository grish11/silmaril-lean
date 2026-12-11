module

public import Silmaril.Apps.Sqlar.MkdirLoop
import Silmaril.Proofs.Apps.Sqlar.Parents
import Silmaril.Proofs.Apps.Sqlar.FlatFiles
import Silmaril.Proofs.Apps.Sqlar.LinkLoop

public section
namespace Silmaril.Proofs.Apps.Sqlar.MkdirLoop
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.MkdirLoop
open Silmaril.Apps.Sqlar.OneDir (phases mkdir privateDir)

theorem layout {old : Cache} {ms : Archive}
    (h : LinkLoop.Ready old ms (phases old (ms.map Member.name))) :
    let dirs := (phases old (ms.map Member.name)).mkdir
    dirs.Nodup ∧ dirs.Pairwise (fun x y => x ≤ y ∧ ¬x.startsWith (y ++ "/")) ∧
    (∀ k, k ∈ dirs ↔ footprint ms k ∧ ∀ m ∈ ms, m.name = k → m.content = .directory) := by
  refine ⟨h.once.1, (Parents.order ..).1, ?_⟩
  intro k
  rw [h.mkdir]
  constructor
  · rintro ⟨reach, why⟩
    refine ⟨reach, ?_⟩
    rintro m hm rfl
    rcases why with absent | selected
    · exact False.elim (absent (List.mem_map.mpr ⟨m, hm, rfl⟩))
    · exact (h.selected m hm).mp selected
  · rintro ⟨reach, dir⟩
    by_cases hit : k ∈ ms.map Member.name
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hit
      exact ⟨reach, .inr ((h.selected m hm).mpr (dir m hm rfl))⟩
    · exact ⟨reach, .inl hit⟩

/-- Even at an implicit key, every proper parent already occurred. -/
theorem parents_before {old : Cache} {ms : Archive}
    (h : LinkLoop.Ready old ms (phases old (ms.map Member.name)))
    (paths : ∀ m ∈ ms, Parents.Spelling m.name)
    {before after : List String} {k x : String}
    (split : (phases old (ms.map Member.name)).mkdir = before ++ k :: after)
    (parent : k.startsWith (x ++ "/")) : x ∈ before := by
  have reach := ((h.mkdir k).mp (by simp [split])).1
  simp only [footprint, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at reach
  obtain ⟨m, hm, below⟩ := reach
  have proper : m.name.startsWith (x ++ "/") := by
    rcases below with rfl | child
    · exact parent
    · apply String.startsWith_string_iff.mpr
      have pref := String.startsWith_string_iff.mp child
      rw [String.toList_append] at pref
      exact (String.startsWith_string_iff.mp parent).trans ((List.prefix_append ..).trans pref)
  have hit := (Parents.make_iff old (ms.map Member.name) x).mpr
    (.inl ⟨m.name, List.mem_map.mpr ⟨m, hm, rfl⟩, (Parents.parent_iff (paths m hm) x).mpr proper⟩)
  rw [split, List.mem_append, List.mem_cons] at hit
  rcases hit with seen | rfl | late
  · exact seen
  · have le := (String.startsWith_string_iff.mp parent).length_le
    simp at le
    omega
  · have ordered := (Parents.order old (ms.map Member.name)).1
    rw [split, List.pairwise_append, List.pairwise_cons] at ordered
    exact False.elim ((ordered.2.1.1 x late).2 parent)

private theorem fold (ks : List String) (fs : Vfs) :
    (ks.map fun k => (k, Progress.created)).foldl step fs = ks.foldl mkdir fs := by
  simp [List.foldl_map, step]

theorem interrupted {old : Cache} {ms : Archive}
    (h : LinkLoop.Ready old ms (phases old (ms.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs ms)
    (free : FlatFiles.free fs reserved (phases old (ms.map Member.name)).top)
    {before after : List String} {k : String} (s : Progress)
    (split : (phases old (ms.map Member.name)).mkdir = before ++ k :: after) :
    let keys := ms.map Member.name
    let partialFs := step (before.foldl mkdir fs) (k, s)
    run old fs reserved keys (some (k, s)) = .error partialFs ∧
    (∀ x ∈ before, partialFs x = some privateDir) ∧
    (partialFs k = match s with | .beforeCreate => none | .created => some privateDir) ∧
    (∀ x ∈ after, partialFs x = none) ∧
    (∀ x, x ∉ (phases old keys).mkdir → partialFs x = fs x) ∧
    (∀ m ∈ ms, m.content ≠ .directory → partialFs m.name = none) := by
  let dirs := (phases old (ms.map Member.name)).mkdir
  let prev := before.foldl mkdir fs
  let partialFs := step prev (k, s)
  obtain ⟨unique, _, mem⟩ := layout h
  rw [split, List.nodup_append, List.nodup_cons] at unique
  have first : k ∉ before := by grind
  have empty (x) (hit : x ∈ dirs) : fs x = none := fresh x ((mem x).mp hit).1
  have off (x) (ne : x ≠ k) : partialFs x = prev x := by
    cases s <;> simp [partialFs, step, mkdir, ne]
  have skip (x) (ne : x ≠ k) (no : x ∉ before) : partialFs x = fs x := by
    rw [off x ne]
    simp [prev, Parents.made, no]
  have other (x) (no : x ∉ dirs) : partialFs x = fs x := by
    simp only [dirs, split, List.mem_append, List.mem_cons, not_or] at no
    exact skip x no.2.1 no.1
  refine ⟨?_, ?_, ?_, ?_, other, ?_⟩
  · simp [run, free, split, FlatFiles.visits_prefix _ _ _ _ _ first, fold]
  · intro x hx
    change partialFs x = _
    rw [off x (by grind)]
    simp [prev, Parents.made, hx, empty x (by simp [dirs, split, hx])]
  · have absent : prev k = none := by
      simp [prev, Parents.made, first, empty k (by simp [dirs, split])]
    change partialFs k = _
    cases s <;> simp [partialFs, step, mkdir, absent]
  · intro x hx
    exact (skip x (by grind) (by grind)).trans (empty x (by simp [dirs, split, hx]))
  · intro m hm nd
    have no : m.name ∉ dirs := fun hit => nd (((mem _).mp hit).2 m hm rfl)
    exact (other _ no).trans (fresh _ (List.any_eq_true.mpr ⟨m, hm, by simp⟩))

theorem handoff {old : Cache} {ms : Archive}
    (h : LinkLoop.Ready old ms (phases old (ms.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs ms)
    (free : FlatFiles.free fs reserved (phases old (ms.map Member.name)).top) :
    let keys := ms.map Member.name
    let dirs := (phases old keys).mkdir
    let made := dirs.foldl mkdir fs
    run old fs reserved keys none = .ok made ∧
    (∀ x, made x = if x ∈ dirs then some privateDir else fs x) ∧
    (LinkLoop.regular old keys).foldl (OneDir.file old .installed) made = LinkLoop.prior old fs keys := by
  refine ⟨by simp [run, free, FlatFiles.visits_full, fold], ?_, rfl⟩
  intro x
  rw [Parents.made]
  by_cases hit : x ∈ (phases old (ms.map Member.name)).mkdir
  · simp [hit, fresh x ((h.mkdir x).mp hit).1]
  · simp [hit]

/-- A stop in the live mkdir list bypasses any later installation phases. -/
theorem stopped {argv : List String} {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {p : Plan} (args : Accepted argv c)
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a [] = .ok p) (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (paths : ∀ n ∈ a.filter (selected c.q), Parents.Spelling n.name)
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases (Frames.cache frames) (p.write.map Member.name)).top)
    {before after : List String} {k : String} (s : Progress)
    (split : (phases (Frames.cache frames) (p.write.map Member.name)).mkdir = before ++ k :: after)
    {reply : Option UInt32} (failed : reply ≠ some 0) (next : Vfs → Except Vfs Vfs) :
    let keys := p.write.map Member.name
    let partialFs := step (before.foldl mkdir fs) (k, s)
    (∀ x, k.startsWith (x ++ "/") → x ∈ before) ∧
    (run (Frames.cache frames) fs reserved keys (some (k, s))).bind next = .error partialFs ∧
    FlatFiles.report partialFs p reply none = ⟨partialFs, .empty, 1⟩ := by
  obtain ⟨_, _, _, write, _, _, _, _, h⟩ := LinkLoop.planned args dec adm hp op live paths
  have stop := (interrupted h fs reserved fresh free s split).1
  rw [← write] at paths
  refine ⟨fun _ parent => parents_before h paths split parent, by rw [stop]; rfl, ?_⟩
  obtain ⟨same, _, status, _⟩ := FlatFiles.completion (step (before.foldl mkdir fs) (k, s)) p reply none
  obtain ⟨code, out⟩ := status failed
  generalize FlatFiles.report _ _ _ _ = r at same code out ⊢
  cases r
  simp only at same code out
  rw [same, out, code]

end Silmaril.Proofs.Apps.Sqlar.MkdirLoop
