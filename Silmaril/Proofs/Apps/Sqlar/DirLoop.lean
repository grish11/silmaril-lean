module

public import Silmaril.Apps.Sqlar.DirLoop
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Parents
import Silmaril.Proofs.Apps.Sqlar.FlatFiles

public section
namespace Silmaril.Proofs.Apps.Sqlar.DirLoop
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.DirLoop
open Silmaril.Apps.Sqlar.OneDir (phases metadata Finalize privateDir)

private theorem all (old : Cache) (ks : List String) (fs : Vfs) :
    loop old none ks fs = ks.foldl (metadata old .installed) fs := by
  induction ks generalizing fs with
  | nil => rfl
  | cons k ks ih => simp [loop, ih]

theorem uninterrupted (old : Cache) (fs : Vfs) (reserved keys : List String) :
    run old fs reserved keys none = OneDir.run old fs reserved keys (.finalize .installed) := by
  unfold run OneDir.run
  by_cases free : FlatFiles.free fs reserved (phases old keys).top <;> simp [free, all, written]

theorem singleton (old : Cache) (fs : Vfs) (reserved keys : List String) (s : Finalize)
    {k : String} (one : (phases old keys).finalize = [k]) :
    run old fs reserved keys (some (k, s)) = OneDir.run old fs reserved keys (.finalize s) := by
  unfold run OneDir.run
  by_cases free : FlatFiles.free fs reserved (phases old keys).top <;> simp [free, one, loop, written]

theorem stop_at (old : Cache) (fs : Vfs) (before after : List String) (k : String) (s : Finalize)
    (first : k ∉ before) :
    loop old (some (k, s)) (before ++ k :: after) fs =
      metadata old s (before.foldl (metadata old .installed) fs) k := by
  induction before generalizing fs with
  | nil => simp [loop]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at first
    simp only [List.cons_append, loop, ite_eq_right (Ne.symm first.1), List.foldl_cons, ih _ first.2]

theorem interrupted {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Parents.Layout old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top)
    {before after : List String} {k : String} (s : Finalize)
    (split : (phases old (p.write.map Member.name)).finalize = before ++ k :: after) :
    let l := phases old (p.write.map Member.name)
    let result := run old fs reserved (p.write.map Member.name) (some (k, s))
    (∀ x ∈ before, result x = install fs p.write x) ∧
    (∃ d ∈ p.write, d.name = k ∧ d.content = .directory ∧ result k = some (visible d s)) ∧
    (∀ x ∈ after, result x = written old fs l x ∧ result x = some privateDir) ∧
    (∀ x, x ∉ l.finalize → result x = written old fs l x ∧ result x = install fs p.write x) ∧
    (∀ x, footprint p.write x → x ∉ p.write.map Member.name → result x = some privateDir) ∧
    (∀ m ∈ p.write, m.isFile → result m.name = some m.node) := by
  let keys := p.write.map Member.name
  let l := phases old keys
  let w := written old fs l
  let prev := before.foldl (metadata old .installed) w
  let result := run old fs reserved keys (some (k, s))
  change l.finalize = before ++ k :: after at split
  change Parents.Layout old p.write l at h
  have unique := h.once.2.2
  rw [split, List.nodup_append, List.nodup_cons] at unique
  have first : k ∉ before := by grind
  have current : k ∈ l.finalize := by simp [split]
  obtain ⟨d, hd, eq, dir⟩ := (h.finalize k).mp current
  obtain ⟨_, dc⟩ := h.cached d hd
  rw [eq, dir] at dc
  have effect : result = metadata old s prev k := by
    unfold result run
    change FlatFiles.free fs reserved (phases old keys).top at free
    rw [ite_eq_left free]
    change loop old (some (k, s)) l.finalize w = _
    rw [split, stop_at _ _ _ _ _ _ first]
  have off (x) (ne : x ≠ k) : result x = prev x := by simp [effect, metadata, dc, ne]
  have atPrev (x) : prev x = if x ∈ before then metadata old .installed w x x else w x :=
    Parents.finished _ _ unique.1 _ _
  have pending (x) (hx : x ∈ l.finalize) : w x = some privateDir :=
    Parents.pending h fresh (List.mem_filter.mp (List.mem_reverse.mp hx)).1
  have full := (Parents.success hp h fs reserved fresh free).1
  have target (x) : install fs p.write x =
      if x ∈ l.finalize then metadata old .installed w x x else w x := by
    rw [← full]
    simp only [OneDir.run, free, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact Parents.finished _ _ h.once.2.2 _ _
  have other (x) (hx : x ∉ l.finalize) : result x = w x ∧ result x = install fs p.write x := by
    have ne : x ≠ k := fun same => hx (same ▸ current)
    have skip : x ∉ before := by simp [split] at hx; exact hx.1
    simp [off _ ne, atPrev, skip, target, hx]
  refine ⟨?_, ⟨d, hd, eq, dir, ?_⟩, ?_, other, ?_, ?_⟩
  · intro x hx
    have ne : x ≠ k := fun he => first (he ▸ hx)
    change result x = _
    simp [off _ ne, atPrev, target, split, hx]
  · have start : prev k = some privateDir := by simp [atPrev, first, pending k current]
    have mask : d.row.mode &&& 511 = d.row.mode % 512 := Nat.and_two_pow_sub_one_eq_mod _ 9
    change result k = _
    rw [effect]
    cases s <;> simp [visible, metadata, dc, start, OneFile.step, mask, Member.node, dir, privateDir]
  · intro x hx
    have ne : x ≠ k := by grind
    have skip : x ∉ before := by grind
    have stay : result x = w x := by rw [off _ ne, atPrev, ite_eq_right skip]
    exact ⟨stay, stay.trans (pending _ (by simp [split, hx]))⟩
  · intro x hit absent
    obtain ⟨mk, skip⟩ := (Parents.implicit_iff h x).mpr ⟨hit, absent⟩
    exact (other x skip).1.trans (Parents.pending h fresh mk)
  · intro m hm tag
    have file : m.name ∈ l.files := by
      rw [h.files]
      exact List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, tag⟩, rfl⟩
    have skip : m.name ∉ l.finalize := fun hit =>
      ((h.mkdir _).mp (List.mem_filter.mp (List.mem_reverse.mp hit)).1).2 file
    exact (other _ skip).2.trans (install_member hp fs hm)

theorem completion {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Parents.Layout old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top)
    (stop : Option (String × Finalize)) (reply : Option UInt32) (err : Option Nat)
    (faithful : reply = some 0 → stop = none) :
    let state := run old fs reserved (p.write.map Member.name) stop
    let r := FlatFiles.report state p reply err
    r.fs = state ∧
    (stop ≠ none ∨ reply ≠ some 0 → r.status = 1 ∧ r.out = .empty) ∧
    (stop = none → r.fs = install fs p.write) ∧
    (r.status = 0 → r.fs = install fs p.write ∧ r.out = stdout p) ∧
    (∀ n, reply = some 0 → err = some n →
      r.fs = install fs p.write ∧ r.status = 1 ∧ r.out = (stdout p).extract 0 n) := by
  let state := run old fs reserved (p.write.map Member.name) stop
  let r := FlatFiles.report state p reply err
  obtain ⟨same, ok, failed, output⟩ := FlatFiles.completion state p reply err
  have installed (done : stop = none) : r.fs = install fs p.write := by
    change (FlatFiles.report state p reply err).fs = _
    rw [same]
    unfold state
    rw [done, uninterrupted]
    exact (Parents.success hp h fs reserved fresh free).1
  refine ⟨same, ?_, installed, ?_, ?_⟩
  · intro bad
    exact failed (by grind)
  · intro zero
    obtain ⟨clean, rfl⟩ := ok.mp zero
    exact ⟨installed (faithful clean), output clean⟩
  · intro n clean eq
    subst err
    exact ⟨installed (faithful clean), output clean⟩

end Silmaril.Proofs.Apps.Sqlar.DirLoop
