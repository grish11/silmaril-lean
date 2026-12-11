module

public import Silmaril.Apps.Sqlar.Replay
public import Silmaril.Formats.Sqlite.Sqlar.Native.Image
import Silmaril.Formats.Sqlite.Sqlar.Native.Thms
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Front
import Silmaril.Proofs.Apps.Sqlar.Replay
import Silmaril.Proofs.Apps.Sqlar.Put

public section
namespace Silmaril.Apps.Sqlar
open Formats.Sqlite.Sqlar

/-! ## From argument tokens to a call -/

theorem no_environment (sh : Bool) : (grammar sh).envVars = [] := by
  cases sh <;> decide

theorem translate_iff (sh : Bool) (m : Cli.Matches) (c : Call) :
    translate sh m = .ok c ↔ Translates sh m c :=
  Proofs.Apps.Sqlar.translate_iff sh m c

theorem parse_iff (argv : List String) (c : Call) :
    parse argv = .run c ↔ Accepted argv c :=
  Proofs.Apps.Sqlar.parse_iff argv c

theorem refusal {argv : List String} {text : Option (Cli.Channel × String)} {code : UInt32}
    (h : parse argv = .stop text code) : ¬∃ c, Accepted argv c := by
  rintro ⟨c, hc⟩
  rw [(parse_iff argv c).mpr hc] at h
  cases h

theorem translation_error {sh : Bool} {m : Cli.Matches} {reason : String}
    (h : translate sh m = .error reason) :
    dispatch sh (.run m) = .stop (some (.stderr, "sqlar-lean: " ++ reason)) 2 := by
  simp [dispatch, h]

theorem resolved_options {sh : Bool} {m : Cli.Matches} {c : Call} (h : Translates sh m c) :
    c.q.dryrun = (sh && m.flag "dryrun") ∧ c.compress = (sh || !m.flag "no-compress") ∧
    c.native = m.flag "native" ∧ c.q.names = operands sh c.q.op m := by
  obtain ⟨_, _, _, _, _, _, eq⟩ := h
  rw [eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem native_only_list {argv : List String} {c : Call}
    (h : Accepted argv c) (hn : c.native) : c.q.op = .list :=
  Proofs.Apps.Sqlar.native_only_list h hn

theorem dialect_policy {argv : List String} {c : Call} (h : Accepted argv c) :
    c.q.shell = dialect argv ∧
    (c.q.shell → c.compress) ∧ (¬c.q.shell → ¬c.q.dryrun ∧ c.q.glob) ∧
    (c.q.op = .remove → c.q.names ≠ []) :=
  Proofs.Apps.Sqlar.dialect_policy h

/-! ## Listing and removal -/

theorem slice_input (c : Call) (ho : Slice c.q) :
    c.input.adds = false ∧ c.input.sources = [] ∧ c.input.confirm = c.input.edit ∧
    (c.input.edit ↔ c.q.op = .remove ∧ ¬c.q.dryrun) :=
  Proofs.Apps.Sqlar.slice_input c ho

theorem slice_ready (q : Request) (a : Archive) (ho : Slice q) :
    (∃ p, plan q a [] = .ok p) ↔ Tree a ∧ selectorsOK q a :=
  Proofs.Apps.Sqlar.slice_ready q a ho

theorem slice_plan {q : Request} {a disk : Archive} {p : Plan}
    (op : Slice q) (h : plan q a disk = .ok p) :
    p.edit = ⟨keys q a, []⟩ ∧ p.write = [] ∧ p.lines = lines q a :=
  Proofs.Apps.Sqlar.slice_plan op h

/-! ## Transaction replay -/

theorem deleteKeys_apply (ks : List String) (a : Archive) :
    deleteKeys ks (a.map Member.row) = ((Edit.mk ks []).apply a).map Member.row :=
  Proofs.Apps.Sqlar.deleteKeys_apply ks a

theorem slice_replay {q : Request} {a : Archive} {p : Plan} (ho : Slice q)
    (h : plan q a [] = .ok p) :
    effects p = packet (keys q a) [] [] ∧
    deleteKeys (keys q a) (a.map Member.row) = (p.edit.apply a).map Member.row ∧
    stdout p = (String.join ((lines q a).map (· ++ "\n"))).toUTF8 :=
  Proofs.Apps.Sqlar.slice_replay ho h

theorem commit_iff (a seen : Archive) (p : Plan) :
    answer a p seen = "commit" ↔ seen = expected a p.edit :=
  Proofs.Apps.Sqlar.commit_iff a seen p

theorem atomic_outcome {Extra : Type} (db : Database Extra) (stage : Stage)
    {q : Request} {p : Plan} (ho : Slice q) (h : plan q db.archive [] = .ok p) :
    let o := observe db (keys q db.archive) (stdout p) stage
    o.unrelated = db.unrelated ∧
      (o.rows = db.archive.map Member.row ∨ o.rows = (db.apply p.edit).archive.map Member.row) ∧
      (o.status = 0 → o.rows = (db.apply p.edit).archive.map Member.row ∧ o.out = stdout p) :=
  Proofs.Apps.Sqlar.atomic_outcome db stage ho h

theorem output_failure {Extra : Type} (db : Database Extra) (n : Nat)
    {q : Request} {p : Plan} (ho : Slice q) (h : plan q db.archive [] = .ok p) :
    observe db (keys q db.archive) (stdout p) (.outputError n) =
      ⟨(db.apply p.edit).archive.map Member.row, db.unrelated, (stdout p).extract 0 n, 1⟩ := by
  simp [observe, observeRows, (slice_replay ho h).2.1, Database.apply]

/-! ## Composition -/

theorem accepted_plan (argv : List String) (c : Call) (a : Archive) (ho : Slice c.q) :
    (parse argv = .run c ∧ ∃ p, plan c.q a [] = .ok p) ↔
      Accepted argv c ∧ Tree a ∧ selectorsOK c.q a := by
  rw [parse_iff, slice_ready _ _ ho]

theorem native_output {argv : List String} {c : Call} {bytes : Formats.Bytes}
    {rows : List Native.Slots} {a : Archive} {p : Plan}
    (hc : parse argv = .run c) (hn : c.native) (hs : Native.Source bytes rows)
    (hr : Native.read? bytes = some a) (hp : plan c.q a [] = .ok p) :
    (Native.projection a).Perm rows ∧ p.edit = {} ∧ p.write = [] ∧
      p.lines = (a.filter (selected c.q)).map (listing c.q) :=
  Native.native_listing hs hr (native_only_list ((parse_iff ..).mp hc) hn) hp

/-- No assumption that the host ran the correct DELETE sequence is needed
to characterize an authorized readback. The readback must be faithful. -/
theorem accepted_commit {argv : List String} {c : Call} {a seen : Archive} {p : Plan}
    (parsed : parse argv = .run c) (op : Slice c.q) (gate : c.input.confirm)
    (planned : plan c.q a [] = .ok p) (ack : answer a p seen = "commit") :
    Accepted argv c ∧ c.q.op = .remove ∧ ¬c.q.dryrun ∧ ¬c.native ∧
    seen.map Member.row = deleteKeys (keys c.q a) (a.map Member.row) ∧
    (∀ m, m ∈ seen ↔ m ∈ a ∧ selected c.q m = false) ∧
    p.write = [] ∧ p.lines = lines c.q a :=
  Proofs.Apps.Sqlar.accepted_commit parsed op gate planned ack

/-! ## Source admission, edit instructions and transaction readback -/

theorem adds_input (c : Call) (ho : c.q.op.adds) :
    c.input.adds ∧ c.input.sources = c.q.names ∧ c.input.compress = c.compress ∧
    (c.input.confirm ↔ ¬c.q.dryrun) :=
  Proofs.Apps.Sqlar.adds_input c ho

theorem adds_ready (q : Request) (a disk : Archive) (ho : q.op.adds) :
    (∃ p, plan q a disk = .ok p) ↔ Tree a ∧ Tree disk ∧ Tree ((edits q a disk).apply a) :=
  Proofs.Apps.Sqlar.adds_ready q a disk ho

theorem duplicate_refusal (q : Request) (a disk : Archive)
    (h : ¬(a.map Member.name).Nodup ∨ ¬(disk.map Member.name).Nodup) :
    plan q a disk = .error "invalid archive or source tree" :=
  Proofs.Apps.Sqlar.duplicate_refusal q a disk h

theorem adds_plan {q : Request} {a disk : Archive} {p : Plan}
    (ho : q.op.adds) (hp : plan q a disk = .ok p) :
    let e := edits q a disk
    p.edit = (if q.dryrun then {} else e) ∧ p.write = [] ∧
    effects p = packet p.edit.erase (instructions p.edit.put) [] ∧
    p.lines = (if q.dryrun then e.erase.map ("DELETE " ++ ·) ++ e.put.map (fun m => "PUT " ++ m.name)
      else if q.verbose then e.put.map (added q) else []) :=
  Proofs.Apps.Sqlar.adds_plan ho hp

theorem preview_replay {c : Call} {a disk : Archive} {p : Plan} (cache : Cache)
    (hd : c.q.dryrun) (hp : plan c.q a disk = .ok p) :
    ¬c.input.edit ∧ ¬c.input.confirm ∧ effects p = packet [] [] [] ∧
    replay cache p.edit.erase (instructions p.edit.put) (a.map Member.row) =
      some (a.map Member.row) :=
  Proofs.Apps.Sqlar.preview_replay cache hd hp

theorem source_binding {s : Source} {k : String} {compress : Bool} {m : Member}
    (h : fromDisk k s.mode s.mtime s.content s.candidate compress = .ok m) :
    m.content = s.content ∧ m.row = s.bindRow k (usePacked m) :=
  Proofs.Apps.Sqlar.source_binding h

/-- The logical replay keeps insertion order until the readback SELECT. -/
theorem put_replay {q : Request} {a disk : Archive} {p : Plan}
    {cache : Cache} {compress : Bool} (hc : Cached cache compress disk)
    (hp : plan q a disk = .ok p) :
    bindings cache (instructions p.edit.put) = some (p.edit.put.map Member.row) ∧
    replay cache p.edit.erase (instructions p.edit.put) (a.map Member.row) =
      some ((p.edit.apply a).map Member.row) :=
  Proofs.Apps.Sqlar.put_replay hc hp

theorem ordered_commit_iff {q : Request} {a disk seen : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (ha : a.Pairwise (fun m n => Native.byName m n)) :
    answer a p seen = "commit" ↔
      seen.Perm (p.edit.apply a) ∧ seen.Pairwise (fun m n => Native.byName m n) :=
  Proofs.Apps.Sqlar.ordered_commit_iff hp ha

/-- The gate needs a faithful readback even if the interpreter misapplied instructions.
The cache premise of `put_replay` is unnecessary for this result. -/
theorem accepted_put_commit {argv : List String} {c : Call} {a disk seen : Archive} {p : Plan}
    (parsed : parse argv = .run c) (adds : c.q.op.adds) (gate : c.input.confirm)
    (planned : plan c.q a disk = .ok p) (ack : answer a p seen = "commit") :
    Accepted argv c ∧ ¬c.q.dryrun ∧ ¬c.native ∧ p.write = [] ∧
    p.edit = edits c.q a disk ∧ seen.Perm (p.edit.apply a) ∧ (seen.map Member.name).Nodup ∧
    (∀ m, m ∈ seen ↔ (m ∈ a ∧ p.edit.keeps m.name) ∨ m ∈ p.edit.put) :=
  Proofs.Apps.Sqlar.accepted_put_commit parsed adds gate planned ack

/-- At a replaced key only the exact source member can survive. -/
theorem put_key {q : Request} {a disk seen : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (ack : answer a p seen = "commit")
    {src : Member} (hs : src ∈ p.edit.put) :
    ∀ m, m.name = src.name → (m ∈ seen ↔ m = src) :=
  Proofs.Apps.Sqlar.put_key hp ack hs

theorem update_skip {q : Request} {a disk seen : Archive} {p : Plan}
    (op : q.op = .update) (hp : plan q a disk = .ok p) (ack : answer a p seen = "commit")
    {src : Member} (hs : src ∈ disk) (skip : unchanged a src) :
    ∀ m, m.name = src.name → (m ∈ seen ↔ m ∈ a) :=
  Proofs.Apps.Sqlar.update_skip op hp ack hs skip

theorem authorized_outcome {Extra : Type} (db : Database Extra) (stage : Stage)
    {seen : Archive} {p : Plan} (ack : answer db.archive p seen = "commit") :
    let o := observeRows db (seen.map Member.row) (stdout p) stage
    let result := (expected db.archive p.edit).map Member.row
    o.unrelated = db.unrelated ∧ (o.rows = db.archive.map Member.row ∨ o.rows = result) ∧
    (o.status = 0 → o.rows = result ∧ o.out = stdout p) ∧
    (∀ n, stage = .outputError n → o.rows = result ∧ o.out = (stdout p).extract 0 n) :=
  Proofs.Apps.Sqlar.authorized_outcome db stage ack

end Silmaril.Apps.Sqlar
