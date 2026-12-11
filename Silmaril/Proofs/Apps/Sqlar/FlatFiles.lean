module

public import Silmaril.Apps.Sqlar.FlatFiles
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.OneFile
import Silmaril.Proofs.Apps.Sqlar.Put

public section
namespace Silmaril.Proofs.Apps.Sqlar.FlatFiles
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar
open Silmaril.Apps.Sqlar.FlatFiles Silmaril.Apps.Sqlar.OneFile

theorem completion (fs : Vfs) (p : Plan) (reply : Option UInt32) (err : Option Nat) :
    let r := report fs p reply err
    r.fs = fs ∧ (r.status = 0 ↔ reply = some 0 ∧ err = none) ∧
    (reply ≠ some 0 → r.status = 1 ∧ r.out = .empty) ∧
    (reply = some 0 → match err with
      | none => r.out = stdout p
      | some n => r.status = 1 ∧ r.out = (stdout p).extract 0 n) := by
  cases reply with
  | none => simp [report]
  | some code =>
    by_cases h : code = 0 <;> cases err <;> simp [report, completedOutput?, h]

theorem planned {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a disk : Archive} {p : Plan} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (hp : plan c.q a disk = .ok p)
    (op : c.q.op = .extract) (live : ¬c.q.dryrun) (files : regular p.write) :
    ¬c.input.edit ∧ c.input.sources = [] ∧ p.edit = {} ∧ p.write = a.filter (selected c.q) ∧
    p.lines = (if c.q.verbose then p.write.map Member.name else []) ∧
    Ready (Frames.cache frames) p := by
  obtain ⟨tree, _, _, _, _, eq⟩ := (plan_iff ..).mp hp
  have pick : p.write = a.filter (selected c.q) := by simp [eq, live, proposal, extracted, op]
  have edit : p.edit = {} := by simp [eq, live, proposal, edits, op]
  refine ⟨by simp [Call.input, op, Op.adds], by simp [Call.input, op, Op.adds], edit, pick,
    by simp [eq, live, proposal, op], ?_⟩
  have cache : ∀ m ∈ p.write, Flat m.name ∧ ∃ b packed, m.content = .file b ∧
      Frames.cache frames m.name = some ⟨m.row.mode, m.row.mtime, .file b, packed⟩ := by
    intro m hm
    obtain ⟨flat, b, file⟩ := files m hm
    have mem := ((plan_safe hp).2 m hm).2.1
    obtain ⟨_, _, f, _, _, _, _, bound, _⟩ := OneFile.file_frame dec adm mem file
    exact ⟨flat, b, f.packed, file, bound⟩
  refine ⟨by simp [effects, instructions, edit], ?_, ?_, cache⟩
  · rw [pick]
    exact (List.filter_sublist.map Member.name).nodup (tree_keys tree)
  · have notLink : ∀ k ∈ p.write.map Member.name, linkKey (Frames.cache frames) k = false := by
      rintro k hk
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
      obtain ⟨_, _, _, _, bound⟩ := cache m hm
      simp [linkKey, bound]
    unfold order
    rw [List.filter_eq_self.mpr (by simpa using notLink), List.filter_eq_nil_iff.mpr (by simpa using notLink)]
    exact List.append_nil _

private theorem outside (old : Cache) (reserved : List String) (fs : Vfs) (log : List Visit)
    (k : String) (absent : k ∉ log.map Prod.fst) : run old reserved fs log k = fs k := by
  induction log generalizing fs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    change run old reserved (applyAt fs v.1 (trace old fs reserved v.1 v.2)) vs k = _
    rw [ih _ absent.2]
    simp [applyAt, absent.1]

/-- After key resolution and exclusive creation checks, the visible
effects depend only on the admitted bytes, metadata and progress. -/
theorem at_fresh {m : Member} {b : ByteArray} (file : m.content = .file b) (s : Progress)
    {fs : Vfs} (fresh : fs m.name = none) :
    applyAt fs m.name (steps b m.row.mode m.row.mtime s) m.name = visible m b s := by
  have mask : m.row.mode &&& 511 = m.row.mode % 512 := Nat.and_two_pow_sub_one_eq_mod _ 9
  cases s <;> simp [applyAt, fresh, steps, step, visible, mask, Member.node, file]

private theorem at_visit {old : Cache} {p : Plan} (ready : Ready old p) {m : Member}
    (hm : m ∈ p.write) {b : ByteArray} (file : m.content = .file b) (s : Progress)
    {fs : Vfs} {reserved : List String} (fresh : fs m.name = none) (ok : m.name ∉ reserved)
    {log : List Visit} (uniq : (log.map Prod.fst).Nodup) (mem : (m.name, s) ∈ log) :
    run old reserved fs log m.name = visible m b s := by
  induction log generalizing fs with
  | nil => simp at mem
  | cons v vs ih =>
    obtain ⟨other, tail⟩ := List.nodup_cons.mp uniq
    change run old reserved (applyAt fs v.1 (trace old fs reserved v.1 v.2)) vs m.name = _
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [outside _ _ _ _ _ other]
      obtain ⟨flat, data, _, content, bound⟩ := ready.files m hm
      have : data = b := Content.file.inj (content.symm.trans file)
      have safe := member_component m m.name (by rw [flat]; simp)
      simpa [trace, flat, safe, fresh, ok, bound, this] using at_fresh file s fresh
    · have ne : m.name ≠ v.1 := fun eq => other (List.mem_map.mpr ⟨_, mem, eq⟩)
      exact ih (by simp [applyAt, ne, fresh]) tail mem

private theorem available {fs : Vfs} {reserved : List String} {p : Plan}
    (ok : free fs reserved (p.write.map Member.name)) {m : Member} (hm : m ∈ p.write) :
    fs m.name = none ∧ m.name ∉ reserved := by
  simpa using List.all_eq_true.mp ok m.name (List.mem_map.mpr ⟨m, hm, rfl⟩)

private theorem persists {old : Cache} {fs : Vfs} {reserved : List String} {p : Plan}
    (ready : Ready old p) (ok : free fs reserved (p.write.map Member.name))
    {log : List Visit} (uniq : (log.map Prod.fst).Nodup) {m : Member} (hm : m ∈ p.write)
    (hit : (m.name, Progress.installed) ∈ log) :
    run old reserved fs log m.name = some m.node := by
  obtain ⟨_, _, _, file, _⟩ := ready.files m hm
  obtain ⟨fresh, allow⟩ := available ok hm
  exact at_visit ready hm file _ fresh allow uniq hit

theorem visits_full {α : Type} (full : α) (ks : List String) :
    visitsUntil full ks none = ks.map (fun k => (k, full)) := by
  induction ks <;> simp_all [visitsUntil]

theorem visits_prefix {α : Type} (full s : α) (before after : List String) (k : String)
    (first : k ∉ before) :
    visitsUntil full (before ++ k :: after) (some (k, s)) =
      before.map (fun x => (x, full)) ++ [(k, s)] := by
  induction before with
  | nil => simp [visitsUntil]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at first
    simp only [List.cons_append, List.map_cons, visitsUntil, ite_eq_right first.1, ih first.2]

private theorem visits_all (ms : Archive) : visits (ms.map Member.name) none = installed ms := by
  simp [visits, visits_full, installed, Function.comp_def]

private theorem visits_cut (pre post : Archive) (m : Member) (s : Progress)
    (fresh : m.name ∉ pre.map Member.name) :
    visits ((pre ++ m :: post).map Member.name) (some (m.name, s)) =
      installed pre ++ [(m.name, s)] := by
  rw [visits, List.map_append, List.map_cons, visits_prefix _ _ _ _ _ fresh]
  simp [installed, Function.comp_def]

private theorem log_keys (ms : Archive) : (installed ms).map Prod.fst = ms.map Member.name := by
  simp [installed, Function.comp_def]

theorem preflight {old : Cache} {fs : Vfs} {reserved : List String} {p : Plan}
    {m : Member} (hm : m ∈ p.write) (bad : fs m.name ≠ none ∨ m.name ∈ reserved)
    (stop : Option Visit) {reply : Option UInt32} (failed : reply ≠ some 0) :
    let log := schedule old fs reserved p stop
    log = [] ∧ report (run old reserved fs log) p reply none = ⟨fs, .empty, 1⟩ := by
  have blocked : ¬free fs reserved (p.write.map Member.name) := fun ok => by
    obtain ⟨fresh, allow⟩ := available ok hm
    exact bad.elim (fun no => no fresh) allow
  cases reply <;> simp_all [schedule, report, run, completedOutput?]

theorem finished {old : Cache} {fs : Vfs} {reserved : List String} {p : Plan}
    (ready : Ready old p) (ok : free fs reserved (p.write.map Member.name))
    (reply : Option UInt32) (err : Option Nat) :
    let log := schedule old fs reserved p none
    let r := report (run old reserved fs log) p reply err
    log = installed p.write ∧ (∀ m ∈ p.write, r.fs m.name = some m.node) ∧
      (∀ k, k ∉ p.write.map Member.name → r.fs k = fs k) := by
  simp only [schedule, ok, ↓reduceIte, ready.ordered, visits_all, (completion ..).1, true_and]
  have uniq := ready.unique
  rw [← log_keys] at uniq
  exact ⟨fun m hm => persists ready ok uniq hm (List.mem_map.mpr ⟨m, hm, rfl⟩),
    fun k hk => outside _ _ _ _ k (by rwa [log_keys])⟩

theorem interrupted {old : Cache} {fs : Vfs} {reserved : List String} {p : Plan}
    (ready : Ready old p) (ok : free fs reserved (p.write.map Member.name))
    {pre post : Archive} {m : Member} {b : ByteArray} (cut : p.write = pre ++ m :: post)
    (file : m.content = .file b) (s : Progress) {reply : Option UInt32} (failed : reply ≠ some 0) :
    let log := schedule old fs reserved p (some (m.name, s))
    let r := report (run old reserved fs log) p reply none
    log = installed pre ++ [(m.name, s)] ∧ r.status = 1 ∧ r.out = .empty ∧
      (∀ x ∈ pre, r.fs x.name = some x.node) ∧ r.fs m.name = visible m b s ∧
      (∀ x ∈ post, x.name ∉ log.map Prod.fst ∧ r.fs x.name = fs x.name) ∧
      (∀ k, k ∉ log.map Prod.fst → r.fs k = fs k) := by
  have uniq := ready.unique
  rw [cut, List.map_append, List.map_cons] at uniq
  obtain ⟨before, after, disjoint⟩ := List.nodup_append.mp uniq
  have first : m.name ∉ pre.map Member.name := fun h => disjoint _ h _ (by simp) rfl
  let log := installed pre ++ [(m.name, s)]
  have keys : log.map Prod.fst = pre.map Member.name ++ [m.name] := by
    simp [log, log_keys]
  have used : (log.map Prod.fst).Nodup := by
    rw [keys, List.nodup_append]
    exact ⟨before, by simp, fun k hk j hj => disjoint k hk j (by simp_all)⟩
  have order : schedule old fs reserved p (some (m.name, s)) = log := by
    simp only [schedule, ok, ↓reduceIte, ready.ordered]
    rw [cut, visits_cut _ _ _ _ first]
  have hm : m ∈ p.write := by simp [cut]
  obtain ⟨fresh, allow⟩ := available ok hm
  have finish := completion (run old reserved fs log) p reply none
  obtain ⟨code, output⟩ := finish.2.2.1 failed
  simp only [order, finish.1]
  refine ⟨rfl, code, output, ?_, at_visit ready hm file s fresh allow used (by simp [log]),
    ?_, outside _ _ _ _⟩
  · intro x hx
    apply persists ready ok used (by simp [cut, hx])
    exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro x hx
    have key : x.name ∈ post.map Member.name := List.mem_map.mpr ⟨x, hx, rfl⟩
    have unseen : x.name ∉ log.map Prod.fst := by
      rw [keys, List.mem_append, List.mem_singleton]
      rintro (earlier | eq)
      · exact disjoint _ earlier _ (List.mem_cons_of_mem _ key) rfl
      · exact (List.nodup_cons.mp after).1 (eq ▸ key)
    exact ⟨unseen, outside _ _ _ _ _ unseen⟩

theorem success {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a disk : Archive} {p : Plan} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (hp : plan c.q a disk = .ok p)
    (op : c.q.op = .extract) (live : ¬c.q.dryrun) (files : regular p.write)
    (fs : Vfs) (reserved : List String) (stop : Option Visit)
    (reply : Option UInt32) (err : Option Nat)
    (faithful : reply = some 0 → free fs reserved (p.write.map Member.name) ∧ stop = none) :
    let old := Frames.cache frames
    let log := schedule old fs reserved p stop
    let r := report (run old reserved fs log) p reply err
    r.status = 0 → log = installed p.write ∧ r.out = stdout p ∧
      ∀ m ∈ p.write, r.fs m.name = install fs p.write m.name := by
  intro old log r code
  have endState := completion (run old reserved fs log) p reply err
  obtain ⟨clean, noError⟩ := endState.2.1.mp code
  obtain ⟨ok, noStop⟩ := faithful clean
  subst stop
  subst err
  have ready := (planned dec adm hp op live files).2.2.2.2.2
  obtain ⟨all, exactNodes, _⟩ := finished ready ok reply none
  exact ⟨all, endState.2.2.2 clean, fun m hm => (exactNodes m hm).trans (install_member hp fs hm).symm⟩

end Silmaril.Proofs.Apps.Sqlar.FlatFiles
