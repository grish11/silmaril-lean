module

public import Silmaril.Apps.Sqlar.OneLink
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Frames
import Silmaril.Proofs.Apps.Sqlar.OneFile
import Silmaril.Proofs.Apps.Sqlar.OneDir
import Silmaril.Proofs.Apps.Sqlar.Parents
import Silmaril.Proofs.Apps.Sqlar.Put
import Silmaril.Proofs.Apps.Sqlar.FlatFiles

public section
namespace Silmaril.Proofs.Apps.Sqlar.OneLink
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.OneLink
open Silmaril.Apps.Sqlar.OneDir (phases isDir)

theorem link_frame {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {m : Member} {t : String} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (hm : m ∈ a) (link : m.content = .link t) :
    ∃ lo hi f, Frames.Span body lo f hi ∧ f.h.tag = "text" ∧ f.h.target = some t ∧
      f.h.raw = 0 ∧ f.h.packed = 0 ∧ m.row = ⟨f.name, f.h.mode, f.h.mtime, -1, .text t⟩ ∧
      Frames.cache frames m.name = some ⟨m.row.mode, m.row.mtime, .link t, f.packed⟩ := by
  have mem : Except.ok m ∈ frames.map Frames.Frame.archived := by
    rw [OneFile.archived_order adm]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  obtain ⟨f, hf, ok⟩ := List.mem_map.mp mem
  have snap := Frames.decode_sound dec
  obtain ⟨lo, hi, span⟩ := Frames.spans_member snap.2.2.2.1 hf
  have cached := Frames.lookup hf snap.2.2.2.2.1
  obtain ⟨row, content⟩ := admit_preserves ok
  have tgt : f.h.target = some t := by
    cases h : f.h.target <;> by_cases tag : f.h.tag = "blob" <;>
      simp_all [Frames.Frame.source]
  have saved := span
  obtain ⟨_, _, _, _, _, shape, _⟩ := span
  simp [Frames.Shape, tgt] at shape
  obtain ⟨raw, packed, tag, size⟩ := shape
  simp [tgt, size] at row
  refine ⟨lo, hi, f, saved, tag, tgt, raw, packed, row, ?_⟩
  simpa [Member.name, row, Frames.Frame.source, tgt] using cached

theorem parent_refusal {q : Request} {a disk : Archive} {m n : Member} {t : String}
    (hm : m ∈ a) (hn : n ∈ a) (link : m.content = .link t)
    (child : n.name.startsWith (m.name ++ "/")) :
    plan q a disk = .error "invalid archive or source tree" := by
  have bad : ¬Tree a := by
    intro tree
    have dir := Parents.ancestor_dir tree hm hn child
    simp [link] at dir
  simp [plan, bad]

theorem unsafe_target {q : Request} {a disk : Archive} {m : Member} {t : String}
    (op : q.op = .extract) (hm : m ∈ a.filter (selected q)) (link : m.content = .link t)
    (bad : ¬relative t ∨ ¬∃ n ∈ a.filter (selected q), n.isFile ∧ n.name = targetName m.name t) :
    ∃ err, plan q a disk = .error err := by
  cases hp : plan q a disk with
  | error err => exact ⟨err, rfl⟩
  | ok p =>
    have all := ((plan_iff ..).mp hp).2.2.2.2.1
    simp only [extracted, op, ↓reduceIte, List.all_eq_true] at all
    obtain ⟨safe, target⟩ := installable_link _ m t (all m hm) link
    exact False.elim (bad.elim (· safe) (· target))

private theorem only (ks : List String) (unique : ks.Nodup) (k : String)
    (mem : ∀ x, x ∈ ks ↔ x = k) : ks = [k] := by
  cases ks with
  | nil => have := (mem k).mpr rfl; contradiction
  | cons x xs =>
    have eq := (mem x).mp (by simp)
    cases xs with
    | nil => simp [eq]
    | cons y ys =>
      have other := (mem y).mp (by simp)
      simp [eq, other] at unique

theorem planned {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (profile : Profile (a.filter (selected q)) m t) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    p.write = a.filter (selected q) ∧ p.edit = {} ∧ effects p = packet [] [] keys ∧
    (∀ n ∈ a, ¬n.name.startsWith (m.name ++ "/")) ∧ Ready old p.write m t (phases old keys) := by
  obtain ⟨tree, _, _, _, _, eq⟩ := (plan_iff ..).mp hp
  have write : p.write = a.filter (selected q) := by simp [eq, live, proposal, op, extracted]
  have edit : p.edit = {} := by simp [eq, live, proposal, op, edits]
  rw [← write] at profile
  let old := Frames.cache frames
  let ks := p.write.map Member.name
  let l := phases old ks
  have sub : p.write.Sublist a := write ▸ List.filter_sublist
  have unique := (sub.map Member.name).nodup (tree_keys tree)
  have link := profile.2.1
  have paths := profile.2.2
  have noDir (n) (hn : n ∈ p.write) : n.content ≠ .directory := by
    rcases (paths n hn).2 with rfl | ⟨_, file⟩ <;> simp_all
  have noParent (n) (hn : n ∈ p.write) (y) (hy : y ∈ a) : ¬y.name.startsWith (n.name ++ "/") :=
    fun bad => noDir _ hn (Parents.ancestor_dir tree (sub.subset hn) hy bad)
  refine ⟨write, edit, by simp [effects, edit, instructions], noParent m profile.1, ?_⟩
  have cached : ∀ n ∈ p.write, ∃ packed, old n.name = some ⟨n.row.mode, n.row.mtime, n.content, packed⟩ := by
    intro n hn
    rcases (paths n hn).2 with rfl | ⟨b, file⟩
    · obtain ⟨_, _, f, _, _, _, _, _, _, bind⟩ := link_frame dec adm (sub.subset hn) link
      rw [link]
      exact ⟨f.packed, bind⟩
    · obtain ⟨_, _, f, _, _, _, _, bind, _⟩ := OneFile.file_frame dec adm (sub.subset hn) file
      rw [file]
      exact ⟨f.packed, bind⟩
  have tags (n) (hn : n ∈ p.write) :
      isDir old n.name = false ∧ FlatFiles.linkKey old n.name = !n.isFile := by
    obtain ⟨_, bind⟩ := cached n hn
    rcases (paths n hn).2 with rfl | ⟨_, file⟩ <;> simp_all [isDir, FlatFiles.linkKey, Member.isFile]
  have text : FlatFiles.linkKey old m.name := by simp [(tags m profile.1).2, Member.isFile, link]
  have distinct (n) (hn : n ∈ p.write) (tag : n.isFile) : n.name ≠ m.name := by
    have blob := (tags n hn).2
    intro same
    simp [same, text, tag] at blob
  have no (x) (hx : x ∈ ks) : isDir old x = false := by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    exact (tags n hn).1
  have dirs (k) : k ∈ l.mkdir ↔ footprint p.write k ∧ k ∉ ks := by
    rw [show k ∈ l.mkdir ↔ _ from Parents.make_iff old ks k]
    simp only [footprint, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨x, hx, parent⟩ | ⟨hk, dir⟩)
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
        have pref := (Parents.parent_iff (paths n hn).1 k).mp parent
        refine ⟨⟨n, hn, .inr pref⟩, ?_⟩
        intro hk
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
        exact noParent r hr n (sub.subset hn) pref
      · simp [no _ hk] at dir
    · rintro ⟨⟨n, hn, rfl | pref⟩, absent⟩
      · exact False.elim (absent (List.mem_map.mpr ⟨n, hn, rfl⟩))
      · exact .inl ⟨n.name, List.mem_map.mpr ⟨n, hn, rfl⟩, (Parents.parent_iff (paths n hn).1 k).mpr pref⟩
  have last : ks.filter (FlatFiles.linkKey old) = [m.name] := by
    apply only _ (List.filter_sublist.nodup unique)
    intro x
    constructor
    · intro hit
      obtain ⟨hk, ht⟩ := List.mem_filter.mp hit
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hk
      rcases (paths n hn).2 with rfl | ⟨_, file⟩
      · rfl
      · simp [(tags n hn).2, Member.isFile, file] at ht
    · rintro rfl
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m, profile.1, rfl⟩, text⟩
  have files : ks.filter (fun x => !FlatFiles.linkKey old x) = (p.write.filter Member.isFile).map Member.name := by
    rw [show ks = p.write.map Member.name from rfl, List.filter_map]
    congr 1
    exact List.filter_congr fun n hn => by simp [(tags n hn).2]
  have order : l.files = (p.write.filter Member.isFile).map Member.name ++ [m.name] := by
    have all : (FlatFiles.order old ks).filter (fun x => !isDir old x) = FlatFiles.order old ks := by
      apply List.filter_eq_self.mpr
      intro x hx
      have hk : x ∈ ks := by simp [FlatFiles.order] at hx; grind
      simp [no _ hk]
    change (FlatFiles.order old ks).filter _ = _
    rw [all, FlatFiles.order, files, last]
  change Ready old p.write m t l
  refine ⟨profile, cached, ?_, Parents.top_keys _ _ (fun n hn => (paths n hn).1), dirs, order, ?_, ?_⟩
  · obtain ⟨safe, n, hn, tag, name⟩ := installable_link _ m t ((plan_safe hp).2 m profile.1).2.2.2 link
    exact ⟨safe, n, hn, tag, name, distinct n hn tag⟩
  · refine ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (Parents.dedup _), ?_⟩
    rw [order, List.nodup_append]
    refine ⟨(List.filter_sublist.map Member.name).nodup unique, by simp, ?_⟩
    simp
    rintro _ x hx tag rfl
    exact distinct x hx tag
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hit
    obtain ⟨mk, key⟩ := (Parents.finish_iff old ks k).mp hit
    exact ((dirs k).mp mk).2 key

theorem refusal (old : Cache) (fs : Vfs) (reserved keys : List String) (s : Progress)
    (blocked : ¬FlatFiles.free fs reserved (phases old keys).top) :
    run old fs reserved keys s = fs := by simp [run, blocked]

theorem exclusive (old : Cache) (fs : Vfs) (k : String) (s : Progress)
    (existsAt : fs k ≠ none) : place old fs k s = fs := by
  cases h : old k with
  | none => simp [place, h]
  | some src =>
    obtain ⟨mode, time, content, packed⟩ := src
    cases content <;> simp [place, h, existsAt]

theorem replay {old : Cache} {q : Request} {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (hp : plan q a disk = .ok p) (h : Ready old p.write m t (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top) (s : Progress) :
    let w := prior old fs (phases old (p.write.map Member.name))
    let result := run old fs reserved (p.write.map Member.name) s
    w m.name = none ∧
    (result m.name = match s with
      | .createError => none
      | .timeError => some ⟨.link t, none, none⟩
      | .installed => some m.node) ∧
    (∀ x, x ≠ m.name → result x = w x ∧ result x = install fs p.write x) ∧
    (∃ n ∈ p.write, n.isFile ∧ n.name = targetName m.name t ∧
      w n.name = some n.node ∧ result n.name = w n.name) ∧
    (s = .installed → result = install fs p.write) := by
  let keys := p.write.map Member.name
  let l := phases old keys
  let files := (p.write.filter Member.isFile).map Member.name
  let created := l.mkdir.foldl OneDir.mkdir fs
  let w := prior old fs l
  let result := run old fs reserved keys s
  change Ready old p.write m t l at h
  have ordered : l.files = files ++ [m.name] := h.order
  have unique := h.once.2
  rw [ordered, List.nodup_append] at unique
  have wrote : w = files.foldl (OneDir.file old .installed) created := by
    simp [w, prior, DirLoop.written, ordered, created]
  have vacancy (n) (hn : n ∈ p.write) : created n.name = none := by
    have empty : fs n.name = none := fresh _ (List.any_eq_true.mpr ⟨n, hn, by simp⟩)
    have skip : n.name ∉ l.mkdir :=
      fun hit => ((h.mkdir _).mp hit).2 (List.mem_map.mpr ⟨n, hn, rfl⟩)
    simp [created, Parents.made, skip, empty]
  have start : w m.name = none := by
    have skip : m.name ∉ files := by grind
    rw [wrote, OneDir.outside _ _ _ skip, vacancy _ h.profile.1]
  have effect : result = place old w m.name s := by
    unfold result run
    change FlatFiles.free fs reserved (phases old keys).top at free
    rw [ite_eq_left free]
    change (match l.files.getLast? with | some k => place old w k s | none => fs) = _
    simp [ordered]
  obtain ⟨_, bind⟩ := h.cached m h.profile.1
  have link := h.profile.2.1
  rw [link] at bind
  have off (x) (ne : x ≠ m.name) : result x = w x ∧ result x = install fs p.write x := by
    have stay : result x = w x := by simp [effect, place, bind, ne]
    refine ⟨stay, stay.trans ?_⟩
    by_cases hit : x ∈ keys
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hit
      obtain same | ⟨b, hc⟩ := (h.profile.2.2 n hn).2
      · exact False.elim (ne (congrArg Member.name same))
      have member : n.name ∈ files :=
        List.mem_map.mpr ⟨n, List.mem_filter.mpr ⟨hn, by simp [Member.isFile, hc]⟩, rfl⟩
      obtain ⟨_, src⟩ := h.cached n hn
      rw [hc] at src
      rw [wrote, install_member hp fs hn]
      exact OneDir.wrote hc src _ unique.1 member _ (vacancy n hn)
    · have skip : x ∉ files := fun hk => hit ((List.filter_sublist.map Member.name).subset hk)
      have miss : (p.write.find? fun n => n.name == x) = none := by
        simpa [List.find?_eq_none, keys] using hit
      rw [wrote, OneDir.outside _ _ _ skip]
      by_cases reach : footprint p.write x
      · have mk := (h.mkdir x).mpr ⟨reach, hit⟩
        simp [install, reach, miss, created, Parents.made, mk, fresh _ reach, OneDir.privateDir]
      · have no : x ∉ l.mkdir := fun hk => reach ((h.mkdir x).mp hk).1
        simp [install, reach, created, Parents.made, no]
  refine ⟨start, ?_, off, ?_, ?_⟩
  · change result m.name = _
    rw [effect]
    cases s <;> simp [place, bind, start, OneFile.step, Member.node, link]
  · obtain ⟨_, n, hn, tag, name, ne⟩ := h.target
    obtain ⟨stay, full⟩ := off _ ne
    exact ⟨n, hn, tag, name, stay.symm.trans (full.trans (install_member hp fs hn)), stay⟩
  · intro done
    change result = _
    funext x
    by_cases eq : x = m.name
    · subst x
      rw [effect, install_member hp fs h.profile.1]
      simp [place, done, bind, start, OneFile.step, Member.node, link]
    · exact (off x eq).2

theorem completion {old : Cache} {q : Request} {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (hp : plan q a disk = .ok p) (h : Ready old p.write m t (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top)
    (s : Progress) (reply : Option UInt32) (err : Option Nat)
    (faithful : reply = some 0 → s = .installed) :
    let state := run old fs reserved (p.write.map Member.name) s
    let r := FlatFiles.report state p reply err
    r.fs = state ∧ (s ≠ .installed → r.status = 1 ∧ r.out = .empty) ∧
    (s = .installed → r.fs = install fs p.write) ∧
    (r.status = 0 → r.fs = install fs p.write ∧ r.out = stdout p) := by
  let state := run old fs reserved (p.write.map Member.name) s
  obtain ⟨same, ok, failed, output⟩ := FlatFiles.completion state p reply err
  have installed (done : s = .installed) :=
    same.trans ((replay hp h fs reserved fresh free s).2.2.2.2 done)
  refine ⟨same, fun bad => failed (fun clean => bad (faithful clean)), installed, ?_⟩
  intro zero
  obtain ⟨clean, rfl⟩ := ok.mp zero
  exact ⟨installed (faithful clean), output clean⟩

end Silmaril.Proofs.Apps.Sqlar.OneLink
