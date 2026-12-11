module

public import Silmaril.Apps.Sqlar.Replay
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Front

public section
namespace Silmaril.Proofs.Apps.Sqlar
open Silmaril.Apps.Sqlar Silmaril.Formats.Sqlite.Sqlar

theorem slice_plan {q : Request} {a disk : Archive} {p : Plan}
    (op : Slice q) (h : plan q a disk = .ok p) :
    p.edit = ⟨keys q a, []⟩ ∧ p.write = [] ∧ p.lines = lines q a := by
  obtain ⟨_, _, _, _, _, rfl⟩ := (plan_iff ..).mp h
  rcases op with hl | hr <;> cases hdy : q.dryrun <;>
    simp_all [keys, lines, preview, proposal, extracted, edits, Function.comp_def]

private theorem deleteKeys_filter (ks : List String) (rows : List Row) :
    deleteKeys ks rows = rows.filter (fun r => !ks.contains r.name) := by
  induction ks generalizing rows with
  | nil =>
    simp [deleteKeys]
    exact (List.filter_eq_self.mpr (by simp)).symm
  | cons k ks ih =>
    rw [deleteKeys, ih, List.filter_filter]
    congr 1
    funext r
    by_cases e : r.name = k <;> simp [e]

theorem deleteKeys_apply (ks : List String) (a : Archive) :
    deleteKeys ks (a.map Member.row) = ((Edit.mk ks []).apply a).map Member.row := by
  rw [deleteKeys_filter]
  simp [Edit.apply, Edit.keeps, Member.name, List.filter_map, Function.comp_def]

private theorem member_inj {m n : Member} (e : m.row = n.row) : m = n := by
  cases m with | mk r c h =>
    cases n with | mk s d k =>
      cases e
      cases content_unique h k
      rfl

private theorem archive_inj {a b : Archive} (e : a.map Member.row = b.map Member.row) : a = b := by
  induction a generalizing b with
  | nil => simpa using e
  | cons m ms ih =>
    cases b with
    | nil => cases e
    | cons n ns =>
      exact congrArg₂ List.cons (member_inj (List.cons.inj e).1) (ih (List.cons.inj e).2)

theorem commit_iff (a seen : Archive) (p : Plan) :
    answer a p seen = "commit" ↔ seen = expected a p.edit := by
  unfold answer
  split
  · rename_i eq
    exact ⟨fun _ => (archive_inj eq).symm, fun _ => rfl⟩
  · simp_all
    grind

private theorem tree_filter {a : Archive} (h : Tree a) (f : Member → Bool) :
    Tree (a.filter f) := by
  have size : ∀ ms : Archive,
      ((ms.filter f).map fun m => m.row.sz.toNat).sum ≤ (ms.map fun m => m.row.sz.toNat).sum := by
    intro ms
    induction ms with
    | nil => rfl
    | cons m ms ih => cases hf : f m <;> simp [hf] <;> omega
  exact ⟨(List.length_filter_le ..).trans h.1, (size a).trans h.2.1, h.2.2.filter f⟩

theorem slice_ready (q : Request) (a : Archive) (ho : Slice q) :
    (∃ p, plan q a [] = .ok p) ↔ Tree a ∧ selectorsOK q a := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨tree, _, sel, _⟩ := (plan_iff ..).mp h
    exact ⟨tree, sel⟩
  · rintro ⟨tree, sel⟩
    have put : (edits q a []).put = [] := by
      rcases ho with h | h <;> simp [edits, h]
    have write : extracted q a = [] := by
      rcases ho with h | h <;> simp [extracted, h]
    have valid : Tree ((edits q a []).apply a) := by
      simp only [Edit.apply, put, List.append_nil]
      exact tree_filter tree _
    exact ⟨_, (plan_iff ..).mpr ⟨tree, by simp [Tree], sel, valid, by simp [write], rfl⟩⟩

theorem slice_input (c : Call) (ho : Slice c.q) :
    c.input.adds = false ∧ c.input.sources = [] ∧ c.input.confirm = c.input.edit ∧
    (c.input.edit ↔ c.q.op = .remove ∧ ¬c.q.dryrun) := by
  rcases ho with h | h <;> simp [Call.input, Input.confirm, Op.adds, h]

theorem slice_replay {q : Request} {a : Archive} {p : Plan} (ho : Slice q)
    (h : plan q a [] = .ok p) :
    effects p = packet (keys q a) [] [] ∧
    deleteKeys (keys q a) (a.map Member.row) = (p.edit.apply a).map Member.row ∧
    stdout p = (String.join ((lines q a).map (· ++ "\n"))).toUTF8 := by
  obtain ⟨edit, write, out⟩ := slice_plan ho h
  simp [effects, instructions, edit, write, deleteKeys_apply, stdout, out]

theorem atomic_outcome {Extra : Type} (db : Database Extra) (stage : Stage)
    {q : Request} {p : Plan} (ho : Slice q) (h : plan q db.archive [] = .ok p) :
    let o := observe db (keys q db.archive) (stdout p) stage
    o.unrelated = db.unrelated ∧
      (o.rows = db.archive.map Member.row ∨ o.rows = (db.apply p.edit).archive.map Member.row) ∧
      (o.status = 0 → o.rows = (db.apply p.edit).archive.map Member.row ∧ o.out = stdout p) := by
  have replay := (slice_replay ho h).2.1
  cases stage <;> simp [observe, observeRows, replay, Database.apply]
  grind

theorem accepted_commit {argv : List String} {c : Call} {a seen : Archive} {p : Plan}
    (parsed : parse argv = .run c) (op : Slice c.q) (gate : c.input.confirm)
    (planned : plan c.q a [] = .ok p) (ack : answer a p seen = "commit") :
    Accepted argv c ∧ c.q.op = .remove ∧ ¬c.q.dryrun ∧ ¬c.native ∧
    seen.map Member.row = deleteKeys (keys c.q a) (a.map Member.row) ∧
    (∀ m, m ∈ seen ↔ m ∈ a ∧ selected c.q m = false) ∧
    p.write = [] ∧ p.lines = lines c.q a := by
  have accepted := (parse_iff ..).mp parsed
  have live : c.q.op = .remove ∧ ¬c.q.dryrun := by
    exact (slice_input c op).2.2.2.mp gate
  have host : ¬c.native := by
    intro hn
    have hl := native_only_list accepted hn
    rw [live.1] at hl
    cases hl
  have slice : Slice c.q := .inr live.1
  obtain ⟨edit, hw, out⟩ := slice_plan slice planned
  have eq : expected a p.edit = p.edit.apply a := by simp [expected, edit]
  rw [(commit_iff ..).mp ack, eq]
  refine ⟨accepted, live.1, live.2, host, (slice_replay slice planned).2.1.symm, ?_, hw, out⟩
  intro m
  rw [edit]
  simpa [keys, edits, live.1, live.2] using remove_result c.q a [] m live.1

end Silmaril.Proofs.Apps.Sqlar
