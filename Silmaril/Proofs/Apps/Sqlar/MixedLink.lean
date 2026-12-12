module

public import Silmaril.Apps.Sqlar.MixedLink
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.OneLink
import Silmaril.Proofs.Apps.Sqlar.DirLoop
import Silmaril.Proofs.Apps.Sqlar.Parents
import Silmaril.Proofs.Apps.Sqlar.FlatFiles

public section
namespace Silmaril.Proofs.Apps.Sqlar.MixedLink
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.MixedLink
open Silmaril.Apps.Sqlar.OneDir (phases privateDir metadata Finalize)

theorem binding {old : Cache} {ms : Archive}
    (cached : ∀ n ∈ ms, ∃ packed, old n.name = some ⟨n.row.mode, n.row.mtime, n.content, packed⟩)
    (selectedDir : ∀ n ∈ ms, n.name ∈ (phases old (ms.map Member.name)).finalize ↔
      n.content = .directory)
    {k : String} (hit : k ∈ (phases old (ms.map Member.name)).finalize) :
    ∃ d ∈ ms, d.name = k ∧ d.content = .directory ∧
      ∃ packed, old k = some ⟨d.row.mode, d.row.mtime, .directory, packed⟩ := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ((Parents.finish_iff _ _ _).mp hit).2
  have dir := (selectedDir d hd).mp hit
  exact ⟨d, hd, rfl, dir, by simpa [dir] using cached d hd⟩

/-- One completed directory step at each selected key suffices for install. -/
theorem target {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p)
    (cached : ∀ n ∈ p.write, ∃ packed, old n.name = some ⟨n.row.mode, n.row.mtime, n.content, packed⟩)
    (selectedDir : ∀ n ∈ p.write, n.name ∈ (phases old (p.write.map Member.name)).finalize ↔
      n.content = .directory)
    (fs : Vfs) (x : String) :
    let l := phases old (p.write.map Member.name)
    let w := pending fs p.write l
    install fs p.write x = if x ∈ l.finalize then metadata old .installed w x x else w x := by
  dsimp only
  split
  · rename_i hit
    obtain ⟨d, hd, rfl, dir, _, dc⟩ := binding cached selectedDir hit
    have mask : d.row.mode &&& 511 = d.row.mode % 512 := Nat.and_two_pow_sub_one_eq_mod _ 9
    simp [install_member hp fs hd, pending, hit, metadata, dc, privateDir, OneFile.step, Member.node, dir, mask]
  · rename_i miss
    simp [pending, miss]

theorem refusal (old : Cache) (fs : Vfs) (reserved keys : List String) (s : OneLink.Progress)
    (stop : Option (String × Finalize)) (blocked : ¬FlatFiles.free fs reserved (phases old keys).top) :
    run old fs reserved keys s stop = fs := by
  cases s <;> simp [run, blocked, OneLink.refusal _ _ _ _ _ blocked]

theorem link_failure {old : Cache} {q : Request} {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (hp : plan q a disk = .ok p) (h : Ready old p.write m t (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top)
    (s : OneLink.Progress) (failed : s ≠ .installed) (stop : Option (String × Finalize)) :
    let l := phases old (p.write.map Member.name)
    let result := run old fs reserved (p.write.map Member.name) s stop
    result = OneLink.run old fs reserved (p.write.map Member.name) s ∧
    (∀ x ∈ l.mkdir, result x = some privateDir) := by
  let keys := p.write.map Member.name
  have skip : run old fs reserved keys s stop = OneLink.run old fs reserved keys s := by
    cases s <;> simp_all [run]
  refine ⟨skip, ?_⟩
  intro x hx
  obtain ⟨reach, why⟩ := (h.mkdir x).mp hx
  have ne : x ≠ m.name := by
    rintro rfl
    rcases why with absent | dir
    · exact absent (List.mem_map.mpr ⟨m, h.profile.1, rfl⟩)
    · have := (h.selected m h.profile.1).mp dir
      simp [h.profile.2.1] at this
  have off := (OneLink.handoff hp h fs reserved fresh free s).2.2.1 x ne
  change run old fs reserved keys s stop x = _
  rw [skip, off.2]
  rcases why with absent | dir
  · have miss : (p.write.find? fun n => n.name == x) = none := by
      simpa [List.find?_eq_none] using absent
    simp [pending, install, reach, miss, privateDir]
  · simp [pending, dir]

theorem success {old : Cache} {q : Request} {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (hp : plan q a disk = .ok p) (h : Ready old p.write m t (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top) :
    run old fs reserved (p.write.map Member.name) .installed none = install fs p.write := by
  have w := (OneLink.handoff hp h fs reserved fresh free .installed).2.2.2.2 rfl
  simp only [run, free, ↓reduceIte, w, DirLoop.all]
  funext x
  rw [Parents.finished _ _ h.once.2.2]
  exact (target hp h.cached h.selected fs x).symm

theorem interrupted {old : Cache} {q : Request} {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (hp : plan q a disk = .ok p) (h : Ready old p.write m t (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top)
    {before after : List String} {k : String} (s : Finalize)
    (split : (phases old (p.write.map Member.name)).finalize = before ++ k :: after) :
    let keys := p.write.map Member.name
    let w := OneLink.run old fs reserved keys .installed
    let result := run old fs reserved keys .installed (some (k, s))
    (∀ x ∈ before, result x = install fs p.write x) ∧
    (∃ d ∈ p.write, d.name = k ∧ d.content = .directory ∧ result k = some (DirLoop.visible d s)) ∧
    (∀ x ∈ after, result x = w x ∧ result x = some privateDir) ∧
    (∀ x, x ∉ (phases old keys).finalize → result x = w x ∧ result x = install fs p.write x) ∧
    (result m.name = w m.name ∧ result m.name = some m.node) ∧
    (∃ n ∈ p.write, n.isFile ∧ n.name = targetName m.name t ∧
      result n.name = w n.name ∧ result n.name = some n.node) := by
  have w := (OneLink.handoff hp h fs reserved fresh free .installed).2.2.2.2 rfl
  obtain ⟨d, hd, eq, dir, _, dc⟩ := binding h.cached h.selected (k := k) (by simp [split])
  have start (x) (hit : x ∈ (phases old (p.write.map Member.name)).finalize) :
      pending fs p.write (phases old (p.write.map Member.name)) x = some privateDir := by simp [pending, hit]
  obtain ⟨done, atKey, later, other⟩ :=
    DirLoop.prefix_result s split h.once.2.2 dir dc start (target hp h.cached h.selected fs)
  simp only [run, free, ↓reduceIte, w]
  refine ⟨done, ⟨d, hd, eq, dir, atKey⟩, later, other, ?_, ?_⟩
  · have skip : m.name ∉ (phases old (p.write.map Member.name)).finalize := by
      simp [h.selected m h.profile.1, h.profile.2.1]
    simpa only [install_member hp fs h.profile.1] using other _ skip
  · obtain ⟨_, n, hn, file, name, _⟩ := h.target
    have skip : n.name ∉ (phases old (p.write.map Member.name)).finalize := by
      intro hit
      simp [Member.isFile, (h.selected n hn).mp hit] at file
    exact ⟨n, hn, file, name, (other _ skip).1, (other _ skip).2.trans (install_member hp fs hn)⟩

theorem completion {old : Cache} {q : Request} {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (hp : plan q a disk = .ok p) (h : Ready old p.write m t (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top)
    (s : OneLink.Progress) (stop : Option (String × Finalize)) (reply : Option UInt32) (err : Option Nat)
    (faithful : reply = some 0 → s = .installed ∧ stop = none) :
    let state := run old fs reserved (p.write.map Member.name) s stop
    let r := FlatFiles.report state p reply err
    r.fs = state ∧ (s ≠ .installed ∨ stop ≠ none → r.status = 1 ∧ r.out = .empty) ∧
    (s = .installed → stop = none → r.fs = install fs p.write) ∧
    (r.status = 0 → r.fs = install fs p.write ∧ r.out = stdout p) := by
  let state := run old fs reserved (p.write.map Member.name) s stop
  obtain ⟨same, ok, failed, output⟩ := FlatFiles.completion state p reply err
  have done (link : s = .installed) (dirs : stop = none) :
      (FlatFiles.report state p reply err).fs = install fs p.write := by
    rw [same]
    unfold state
    rw [link, dirs, success hp h fs reserved fresh free]
  refine ⟨same, fun bad => failed (by grind), done, ?_⟩
  intro zero
  obtain ⟨clean, rfl⟩ := ok.mp zero
  exact ⟨done (faithful clean).1 (faithful clean).2, output clean⟩

end Silmaril.Proofs.Apps.Sqlar.MixedLink
