module

public import Silmaril.Apps.Sqlar.Replay
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Front
import Silmaril.Proofs.Apps.Sqlar.Replay

public section
namespace Silmaril.Proofs.Apps.Sqlar
open Silmaril.Apps.Sqlar Silmaril.Formats.Sqlite.Sqlar

theorem tree_keys {a : Archive} (h : Tree a) : (a.map Member.name).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ h.2.2
  intro x y hxy
  simp only [compatible, Bool.and_eq_true, bne_iff_ne] at hxy
  exact hxy.1.1

theorem duplicate_refusal (q : Request) (a disk : Archive)
    (h : ¬(a.map Member.name).Nodup ∨ ¬(disk.map Member.name).Nodup) :
    plan q a disk = .error "invalid archive or source tree" := by
  have bad : ¬Tree a ∨ ¬Tree disk := h.imp (fun hn ht => hn (tree_keys ht))
    (fun hn ht => hn (tree_keys ht))
  simp [plan, bad]

theorem source_binding {s : Source} {k : String} {compress : Bool} {m : Member}
    (h : fromDisk k s.mode s.mtime s.content s.candidate compress = .ok m) :
    m.content = s.content ∧ m.row = s.bindRow k (usePacked m) := by
  cases hc : s.content with
  | file bytes =>
    rw [hc] at h
    obtain ⟨content, row⟩ := replay_file h
    refine ⟨content, ?_⟩
    cases hp : usePacked m <;> simpa [Source.bindRow, hc, hp] using row
  | directory | link _ =>
    simp only [hc, fromDisk] at h
    obtain ⟨row, content⟩ := admit_preserves h
    simp [Source.bindRow, hc, row, content, usePacked, storedSize]

private theorem cached_bindings {cache : Cache} {compress : Bool} (ms : Archive)
    (h : Cached cache compress ms) :
    bindings cache (instructions ms) = some (ms.map Member.row) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨s, lookup, admit⟩ := h m (by simp)
    have rest := ih (fun n hn => h n (List.mem_cons_of_mem _ hn))
    unfold bindings instructions at rest ⊢
    simp [lookup, ← (source_binding admit).2, rest]

private theorem replacements (ms : Archive) (rows : List Row)
    (unique : (ms.map Member.name).Nodup) :
    (ms.map Member.row).foldl replaceRow rows =
      rows.filter (fun r => !ms.any (fun m => m.name == r.name)) ++ ms.map Member.row := by
  induction ms generalizing rows with
  | nil =>
    simp
    exact (List.filter_eq_self.mpr (by simp)).symm
  | cons m ms ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have keep : ms.any (fun n => n.name == m.row.name) = false := by
      simpa [Member.name, List.any_eq_false] using fresh
    simp only [List.map_cons, List.foldl_cons, ih _ tail, replaceRow, List.filter_append,
      List.filter_filter, List.filter_cons, keep, Bool.not_false, List.filter_nil, List.any_cons]
    simp [Member.name, Bool.and_comm, bne]

theorem put_replay {q : Request} {a disk : Archive} {p : Plan}
    {cache : Cache} {compress : Bool} (hc : Cached cache compress disk)
    (hp : plan q a disk = .ok p) :
    bindings cache (instructions p.edit.put) = some (p.edit.put.map Member.row) ∧
    replay cache p.edit.erase (instructions p.edit.put) (a.map Member.row) =
      some ((p.edit.apply a).map Member.row) := by
  have hb := cached_bindings p.edit.put (fun m hm => hc m (put_source hp hm).2)
  have unique := tree_keys (plan_safe hp).1
  simp only [Edit.apply, List.map_append, List.nodup_append] at unique
  refine ⟨hb, ?_⟩
  simp [replay, hb, replacements _ _ unique.2.1, deleteKeys_apply,
    Edit.apply, Edit.keeps, List.filter_map, List.filter_filter, Function.comp_def,
    Member.name, Bool.and_comm]

theorem adds_input (c : Call) (ho : c.q.op.adds) :
    c.input.adds ∧ c.input.sources = c.q.names ∧ c.input.compress = c.compress ∧
    (c.input.confirm ↔ ¬c.q.dryrun) := by
  simp [Call.input, ho, Input.confirm]

theorem adds_ready (q : Request) (a disk : Archive) (ho : q.op.adds) :
    (∃ p, plan q a disk = .ok p) ↔ Tree a ∧ Tree disk ∧ Tree ((edits q a disk).apply a) := by
  have sel : selectorsOK q a := by cases h : q.op <;> simp_all [selectorsOK, Op.adds]
  have hw : extracted q a = [] := by cases h : q.op <;> simp_all [extracted, Op.adds]
  simp [plan_iff, sel, hw]

theorem adds_plan {q : Request} {a disk : Archive} {p : Plan}
    (ho : q.op.adds) (hp : plan q a disk = .ok p) :
    let e := edits q a disk
    p.edit = (if q.dryrun then {} else e) ∧ p.write = [] ∧
    effects p = packet p.edit.erase (instructions p.edit.put) [] ∧
    p.lines = (if q.dryrun then e.erase.map ("DELETE " ++ ·) ++ e.put.map (fun m => "PUT " ++ m.name)
      else if q.verbose then e.put.map (added q) else []) := by
  obtain ⟨_, _, _, _, _, rfl⟩ := (plan_iff ..).mp hp
  cases op : q.op <;> simp [op, Op.adds] at ho
  all_goals cases q.dryrun <;> simp [proposal, extracted, preview, effects, op]

theorem preview_replay {c : Call} {a disk : Archive} {p : Plan} (cache : Cache)
    (hd : c.q.dryrun) (hp : plan c.q a disk = .ok p) :
    ¬c.input.edit ∧ ¬c.input.confirm ∧ effects p = packet [] [] [] ∧
    replay cache p.edit.erase (instructions p.edit.put) (a.map Member.row) =
      some (a.map Member.row) := by
  obtain ⟨edit, write⟩ := dryrun_no_effects hp hd
  simp [Call.input, Input.confirm, hd, edit, write, effects, replay, bindings, instructions, deleteKeys]

theorem expected_perm (a : Archive) (e : Edit) : (expected a e).Perm (e.apply a) := by
  unfold expected
  split
  · exact List.Perm.refl _
  · exact List.mergeSort_perm ..

theorem accepted_put_commit {argv : List String} {c : Call} {a disk seen : Archive} {p : Plan}
    (parsed : parse argv = .run c) (adds : c.q.op.adds) (gate : c.input.confirm)
    (planned : plan c.q a disk = .ok p) (ack : answer a p seen = "commit") :
    Accepted argv c ∧ ¬c.q.dryrun ∧ ¬c.native ∧ p.write = [] ∧
    p.edit = edits c.q a disk ∧ seen.Perm (p.edit.apply a) ∧ (seen.map Member.name).Nodup ∧
    (∀ m, m ∈ seen ↔ (m ∈ a ∧ p.edit.keeps m.name) ∨ m ∈ p.edit.put) := by
  have accepted := (parse_iff ..).mp parsed
  have live := (adds_input c adds).2.2.2.mp gate
  have host : ¬c.native := by
    intro hn
    simp [native_only_list accepted hn, Op.adds] at adds
  obtain ⟨edit, hw, _⟩ := adds_plan adds planned
  have perm : seen.Perm (p.edit.apply a) := by
    rw [(commit_iff ..).mp ack]
    exact expected_perm ..
  exact ⟨accepted, live, host, hw, by simpa [live] using edit, perm,
    (perm.map Member.name).nodup_iff.mpr (tree_keys (plan_safe planned).1),
    fun m => perm.mem_iff.trans (apply_mem ..)⟩

theorem authorized_outcome {Extra : Type} (db : Database Extra) (stage : Stage)
    {seen : Archive} {p : Plan} (ack : answer db.archive p seen = "commit") :
    let o := observeRows db (seen.map Member.row) (stdout p) stage
    let result := (expected db.archive p.edit).map Member.row
    o.unrelated = db.unrelated ∧ (o.rows = db.archive.map Member.row ∨ o.rows = result) ∧
    (o.status = 0 → o.rows = result ∧ o.out = stdout p) ∧
    (∀ n, stage = .outputError n → o.rows = result ∧ o.out = (stdout p).extract 0 n) := by
  rw [(commit_iff ..).mp ack]
  cases stage <;> simp [observeRows]
  grind

private theorem key_unique {a : Archive} (h : (a.map Member.name).Nodup)
    {m n : Member} (hm : m ∈ a) (hn : n ∈ a) (eq : n.name = m.name) : n = m := by
  induction a with
  | nil => simp at hm
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    grind

theorem put_key {q : Request} {a disk seen : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (ack : answer a p seen = "commit")
    {src : Member} (hs : src ∈ p.edit.put) :
    ∀ m, m.name = src.name → (m ∈ seen ↔ m = src) := by
  intro m eq
  rw [(commit_iff ..).mp ack, (expected_perm ..).mem_iff]
  have put := (apply_mem p.edit a src).mpr (.inr hs)
  exact ⟨fun hm => key_unique (tree_keys (plan_safe hp).1) put hm eq, fun h => h ▸ put⟩

theorem update_skip {q : Request} {a disk seen : Archive} {p : Plan}
    (op : q.op = .update) (hp : plan q a disk = .ok p) (ack : answer a p seen = "commit")
    {src : Member} (hs : src ∈ disk) (skip : unchanged a src) :
    ∀ m, m.name = src.name → (m ∈ seen ↔ m ∈ a) := by
  have unique := tree_keys ((plan_iff ..).mp hp).2.1
  have skipKey : (edits q a disk).keeps src.name := by
    have none : (edits q a disk).put.any (fun n => n.name == src.name) = false := by
      apply List.any_eq_false.mpr
      intro n hn eq
      obtain ⟨nd, changed⟩ := (update_put q a disk n op).mp hn
      rw [key_unique unique hs nd (beq_iff_eq.mp eq), skip] at changed
      cases changed
    have erase : (edits q a disk).erase = [] := by simp [edits, op]
    simp [Edit.keeps, erase, none]
  intro m eq
  rw [(commit_iff ..).mp ack, (expected_perm ..).mem_iff]
  apply kept
  rw [eq, (adds_plan (by simp [op, Op.adds]) hp).1]
  split
  · simp [Edit.keeps]
  · exact skipKey

theorem ordered_commit_iff {q : Request} {a disk seen : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (ha : a.Pairwise (fun m n => Native.byName m n)) :
    answer a p seen = "commit" ↔
      seen.Perm (p.edit.apply a) ∧ seen.Pairwise (fun m n => Native.byName m n) := by
  have perm := expected_perm a p.edit
  have sorted : (expected a p.edit).Pairwise (fun m n => Native.byName m n) := by
    unfold expected
    split
    · rename_i empty
      simp only [List.isEmpty_iff] at empty
      simp only [Edit.apply, empty, List.append_nil]
      exact ha.filter _
    · apply List.pairwise_mergeSort
      · intro x y z hxy hyz
        simp only [Native.byName, decide_eq_true_eq] at *
        exact Std.le_trans hxy hyz
      · intro x y
        simpa [Native.byName] using (Std.le_total : x.name ≤ y.name ∨ y.name ≤ x.name)
  rw [commit_iff]
  constructor
  · rintro rfl
    exact ⟨perm, sorted⟩
  · rintro ⟨rows, order⟩
    apply List.Perm.eq_of_pairwise _ order sorted (rows.trans perm.symm)
    intro x y hx hy hxy hyx
    simp only [Native.byName, decide_eq_true_eq] at hxy hyx
    exact key_unique (tree_keys (plan_safe hp).1) (perm.mem_iff.mp hy) (rows.mem_iff.mp hx)
      (Std.le_antisymm hxy hyx)

end Silmaril.Proofs.Apps.Sqlar
