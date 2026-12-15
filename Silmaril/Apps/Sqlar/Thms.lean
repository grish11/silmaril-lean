module

public import Silmaril.Apps.Sqlar.Handoff
public import Silmaril.Formats.Sqlite.Sqlar.Native.Image
import Silmaril.Formats.Sqlite.Sqlar.Native.Thms
import Silmaril.Formats.Sqlite.Sqlar.Thms
import Silmaril.Proofs.Apps.Sqlar.Front
import Silmaril.Proofs.Apps.Sqlar.Replay
import Silmaril.Proofs.Apps.Sqlar.Put
import Silmaril.Proofs.Apps.Sqlar.Frames
import Silmaril.Proofs.Apps.Sqlar.OneFile
import Silmaril.Proofs.Apps.Sqlar.FlatFiles
import Silmaril.Proofs.Apps.Sqlar.OneDir
import Silmaril.Proofs.Apps.Sqlar.Parents
import Silmaril.Proofs.Apps.Sqlar.Spelling
import Silmaril.Proofs.Apps.Sqlar.DirLoop
import Silmaril.Proofs.Apps.Sqlar.OneLink
import Silmaril.Proofs.Apps.Sqlar.MixedLink
import Silmaril.Proofs.Apps.Sqlar.LinkLoop
import Silmaril.Proofs.Apps.Sqlar.MkdirLoop
import Silmaril.Proofs.Apps.Sqlar.MemberLoop
import Silmaril.Proofs.Apps.Sqlar.Extraction
import Silmaril.Proofs.Apps.Sqlar.Receipt
import Silmaril.Proofs.Apps.Sqlar.Handoff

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

/-! ## From the bounded snapshot bytes to the source cache -/

namespace Frames

theorem decode_sound {head body : ByteArray} {fs : List Frame}
    (h : decode? head body = some fs) : Snapshot head body fs :=
  Proofs.Apps.Sqlar.Frames.decode_sound h

theorem changed_extent {head body other : ByteArray} {fs : List Frame}
    (ok : decode? head body = some fs) (diff : other.size ≠ body.size) :
    decode? head other = none :=
  Proofs.Apps.Sqlar.Frames.changed_extent ok diff

theorem spans_member {b : ByteArray} {pos : Nat} {fs : List Frame} {f : Frame}
    (hs : Spans b pos fs) (hf : f ∈ fs) : ∃ lo hi, Span b lo f hi :=
  Proofs.Apps.Sqlar.Frames.spans_member hs hf

theorem span_sizes {b : ByteArray} {pos stop : Nat} {f : Frame}
    (h : Span b pos f stop) :
    pos < stop ∧ stop ≤ b.size ∧ f.raw.size = f.h.raw ∧ f.packed.size = f.h.packed :=
  Proofs.Apps.Sqlar.Frames.span_sizes h

theorem frame_binding {b : ByteArray} {lo hi : Nat} {f : Frame} {compress : Bool} {m : Member}
    (hs : Span b lo f hi) (hm : f.disk compress = .ok m) :
    m.content = f.source.content ∧ m.row = f.source.bindRow f.name (usePacked m) ∧
    m.row.sz = f.h.size :=
  Proofs.Apps.Sqlar.Frames.frame_binding hs hm

theorem lookup {fs : List Frame} {f : Frame} (hf : f ∈ fs)
    (unique : (fs.map Frame.name).Nodup) : cache fs f.name = some f.source :=
  Proofs.Apps.Sqlar.Frames.lookup hf unique

theorem sources_sound {i : Input} {head body : ByteArray} {disk : Archive}
    (h : sources? i head body = some disk) :
    ∃ fs, decode? head body = some fs ∧ Snapshot head body fs ∧ Blocks i.sources fs ∧
      fs.map (Frame.disk i.compress) = disk.map Except.ok ∧
      fs.map Frame.name = disk.map Member.name ∧ Cached (cache fs) i.compress disk :=
  Proofs.Apps.Sqlar.Frames.sources_sound h

theorem put_span {i : Input} {q : Request} {a disk : Archive} {head body : ByteArray}
    {p : Plan} {m : Member} (src : sources? i head body = some disk)
    (hp : plan q a disk = .ok p) (hm : m ∈ p.edit.put) :
    ∃ lo hi f, Span body lo f hi ∧ m.name = f.name ∧ m.row.sz = f.h.size ∧
      m.content = f.source.content ∧ m.row = f.source.bindRow f.name (usePacked m) :=
  Proofs.Apps.Sqlar.Frames.put_span src hp hm

theorem sources_replay {c : Call} {a disk : Archive} {head body : ByteArray} {p : Plan}
    (op : c.q.op.adds) (src : sources? c.input head body = some disk)
    (hp : plan c.q a disk = .ok p) :
    ∃ fs, decode? head body = some fs ∧ Snapshot head body fs ∧
      fs.map Frame.name = disk.map Member.name ∧
      effects p = packet p.edit.erase (instructions p.edit.put) [] ∧
      bindings (cache fs) (instructions p.edit.put) = some (p.edit.put.map Member.row) ∧
      replay (cache fs) p.edit.erase (instructions p.edit.put) (a.map Member.row) =
        some ((p.edit.apply a).map Member.row) :=
  Proofs.Apps.Sqlar.Frames.sources_replay op src hp

end Frames

/-! ## One regular file under the exclusive-create host contract -/

namespace OneFile

theorem unsafe_frame {frames : List Frames.Frame} {f : Frames.Frame}
    (hf : f ∈ frames) (unsafeName : ¬relative f.name) :
    ∃ err, frames.mapM Frames.Frame.archived = .error err :=
  Proofs.Apps.Sqlar.OneFile.unsafe_frame hf unsafeName

theorem file_frame {head body bytes : ByteArray} {frames : List Frames.Frame} {a : Archive}
    {m : Member} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (hm : m ∈ a)
    (file : m.content = .file bytes) :
    ∃ lo hi f, Frames.Span body lo f hi ∧ f.name = m.name ∧ f.raw = bytes ∧
      m.row = ⟨f.name, f.h.mode, f.h.mtime, f.h.size, .blob f.packed⟩ ∧
      Frames.cache frames m.name = some ⟨m.row.mode, m.row.mtime, .file bytes, f.packed⟩ ∧
      (if usePacked m then Silmaril.Formats.Compression.zlibDecompress f.packed
        else some f.packed) = some bytes :=
  Proofs.Apps.Sqlar.OneFile.file_frame dec adm hm file

theorem one_iff {q : Request} {a disk : Archive} {p : Plan} {m : Member}
    (hp : plan q a disk = .ok p) :
    p.write = [m] ↔ q.op = .extract ∧ ¬q.dryrun ∧ a.filter (selected q) = [m] :=
  Proofs.Apps.Sqlar.OneFile.one_iff hp

theorem write_key {c : Call} {a disk : Archive} {p : Plan} {m : Member}
    (hp : plan c.q a disk = .ok p) (one : p.write = [m]) :
    c.q.op = .extract ∧ ¬c.q.dryrun ∧ ¬c.input.edit ∧ c.input.sources = [] ∧
    m ∈ a ∧ selected c.q m ∧ p.edit = {} ∧ effects p = packet [] [] [m.name] ∧
    p.lines = (if c.q.verbose then [m.name] else []) :=
  Proofs.Apps.Sqlar.OneFile.write_key hp one

/-- Exclusive creation cannot install any effects on an occupied key. -/
theorem exclusive (fs : Vfs) (k : String) (events : List Effect) (occupied : fs k ≠ none) :
    applyAt fs k events = fs := by
  funext n
  simp [applyAt, occupied]

theorem refusal (old : Cache) (fs : Vfs) (reserved : List String) (k : String)
    (stage : Progress) (bad : ¬component k ∨ k ∈ reserved ∨ fs k ≠ none ∨ stage = .beforeCreate) :
    trace old fs reserved k stage = [] ∧ applyAt fs k (trace old fs reserved k stage) = fs :=
  Proofs.Apps.Sqlar.OneFile.refusal old fs reserved k stage bad

theorem file_replay {head body bytes : ByteArray} {frames : List Frames.Frame}
    {c : Call} {a disk : Archive} {p : Plan} {m : Member}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a disk = .ok p) (one : p.write = [m]) (file : m.content = .file bytes)
    (flat : Flat m.name) (fs : Vfs) (reserved : List String)
    (fresh : fs m.name = none) (allowed : m.name ∉ reserved) (stage : Progress) :
    let events := trace (Frames.cache frames) fs reserved m.name stage
    let result := applyAt fs m.name events
    component m.name ∧ effects p = packet [] [] [m.name] ∧
    events = steps bytes m.row.mode m.row.mtime stage ∧
    (∀ n, n ≠ m.name → result n = fs n) ∧
    match stage with
    | .beforeCreate => result = fs
    | .writeError n => result m.name = some ⟨.file (bytes.extract 0 n), some 384, none⟩
    | .chmodError => result m.name = some ⟨.file bytes, some 384, none⟩
    | .timeError => result m.name = some ⟨.file bytes, some (m.row.mode % 512), none⟩
    | .installed => result m.name = some m.node ∧ result m.name = install fs p.write m.name :=
  Proofs.Apps.Sqlar.OneFile.file_replay dec adm hp one file flat fs reserved fresh allowed stage

end OneFile

/-! ## Extraction order, partial effects and CLI completion -/

namespace FlatFiles
open OneFile

theorem visits_prefix {α : Type} (full s : α) (before after : List String) (k : String)
    (first : k ∉ before) :
    visitsUntil full (before ++ k :: after) (some (k, s)) =
      before.map (fun x => (x, full)) ++ [(k, s)] :=
  Proofs.Apps.Sqlar.FlatFiles.visits_prefix full s before after k first

theorem completion (fs : Vfs) (p : Plan) (reply : Option UInt32) (err : Option Nat) :
    let r := report fs p reply err
    r.fs = fs ∧ (r.status = 0 ↔ reply = some 0 ∧ err = none) ∧
    (reply ≠ some 0 → r.status = 1 ∧ r.out = .empty) ∧
    (reply = some 0 → match err with
      | none => r.out = stdout p
      | some n => r.status = 1 ∧ r.out = (stdout p).extract 0 n) :=
  Proofs.Apps.Sqlar.FlatFiles.completion fs p reply err

theorem planned {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a disk : Archive} {p : Plan} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (hp : plan c.q a disk = .ok p)
    (op : c.q.op = .extract) (live : ¬c.q.dryrun) (files : regular p.write) :
    ¬c.input.edit ∧ c.input.sources = [] ∧ p.edit = {} ∧ p.write = a.filter (selected c.q) ∧
    p.lines = (if c.q.verbose then p.write.map Member.name else []) ∧
    Ready (Frames.cache frames) p :=
  Proofs.Apps.Sqlar.FlatFiles.planned dec adm hp op live files

theorem preflight {old : Cache} {fs : Vfs} {reserved : List String} {p : Plan}
    {m : Member} (hm : m ∈ p.write) (bad : fs m.name ≠ none ∨ m.name ∈ reserved)
    (stop : Option Visit) {reply : Option UInt32} (failed : reply ≠ some 0) :
    let log := schedule old fs reserved p stop
    log = [] ∧ report (run old reserved fs log) p reply none = ⟨fs, .empty, 1⟩ :=
  Proofs.Apps.Sqlar.FlatFiles.preflight hm bad stop failed

theorem finished {old : Cache} {fs : Vfs} {reserved : List String} {p : Plan}
    (ready : Ready old p) (ok : free fs reserved (p.write.map Member.name))
    (reply : Option UInt32) (err : Option Nat) :
    let log := schedule old fs reserved p none
    let r := report (run old reserved fs log) p reply err
    log = installed p.write ∧ (∀ m ∈ p.write, r.fs m.name = some m.node) ∧
      (∀ k, k ∉ p.write.map Member.name → r.fs k = fs k) :=
  Proofs.Apps.Sqlar.FlatFiles.finished ready ok reply err

theorem interrupted {old : Cache} {fs : Vfs} {reserved : List String} {p : Plan}
    (ready : Ready old p) (ok : free fs reserved (p.write.map Member.name))
    {pre post : Archive} {m : Member} {b : ByteArray} (cut : p.write = pre ++ m :: post)
    (file : m.content = .file b) (s : Progress) {reply : Option UInt32} (failed : reply ≠ some 0) :
    let log := schedule old fs reserved p (some (m.name, s))
    let r := report (run old reserved fs log) p reply none
    log = installed pre ++ [(m.name, s)] ∧ r.status = 1 ∧ r.out = .empty ∧
      (∀ x ∈ pre, r.fs x.name = some x.node) ∧ r.fs m.name = visible m b s ∧
      (∀ x ∈ post, x.name ∉ log.map Prod.fst ∧ r.fs x.name = fs x.name) ∧
      (∀ k, k ∉ log.map Prod.fst → r.fs k = fs k) :=
  Proofs.Apps.Sqlar.FlatFiles.interrupted ready ok cut file s failed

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
      ∀ m ∈ p.write, r.fs m.name = install fs p.write m.name :=
  Proofs.Apps.Sqlar.FlatFiles.success dec adm hp op live files fs reserved stop reply err faithful

end FlatFiles

/-! ## One explicit directory with direct regular-file children -/

namespace OneDir

theorem planned {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan} {d : Member} {xs : Archive}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (pick : a.filter (selected q) = d :: xs) (profile : Profile d xs) :
    p.write = d :: xs ∧ p.edit = {} ∧ effects p = packet [] [] ((d :: xs).map Member.name) ∧
    Ready (Frames.cache frames) d xs :=
  Proofs.Apps.Sqlar.OneDir.planned dec adm hp op live pick profile

theorem refusal {old : Cache} {d : Member} {xs : Archive} (ready : Ready old d xs)
    (fs : Vfs) (reserved : List String) (s : OneDir.Stage)
    (bad : fs d.name ≠ none ∨ d.name ∈ reserved ∨ s = .beforeCreate) :
    run old fs reserved ((d :: xs).map Member.name) s = fs :=
  Proofs.Apps.Sqlar.OneDir.refusal ready fs reserved s bad

theorem finalized {old : Cache} {d : Member} {xs : Archive} (ready : Ready old d xs)
    {q : Request} {a disk : Archive} {p : Plan} (hp : plan q a disk = .ok p)
    (write : p.write = d :: xs) (fs : Vfs) (reserved : List String)
    (fresh : Fresh fs p.write) (allowed : d.name ∉ reserved) (s : Finalize) :
    let result := run old fs reserved (p.write.map Member.name) (.finalize s)
    (∀ m ∈ xs, result m.name = install fs p.write m.name) ∧
    (∀ k, k ∉ p.write.map Member.name → result k = fs k) ∧
    result d.name = match s with
      | .chmodError => some privateDir
      | .timeError => some ⟨.directory, some (d.row.mode % 512), none⟩
      | .installed => install fs p.write d.name :=
  Proofs.Apps.Sqlar.OneDir.finalized ready hp write fs reserved fresh allowed s

theorem first_write_error {old : Cache} {d m : Member} {xs : Archive}
    (ready : Ready old d (m :: xs)) {bytes : ByteArray} (content : m.content = .file bytes)
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs (d :: m :: xs))
    (allowed : d.name ∉ reserved) (n : Nat) :
    let result := run old fs reserved ((d :: m :: xs).map Member.name) (.firstWriteError n)
    result d.name = some privateDir ∧
    result m.name = some ⟨.file (bytes.extract 0 n), some 384, none⟩ ∧
    (∀ x ∈ xs, result x.name = none) ∧
    (∀ k, k ≠ d.name → k ≠ m.name → result k = fs k) :=
  Proofs.Apps.Sqlar.OneDir.first_write_error ready content fs reserved fresh allowed n

theorem success {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan} {d : Member} {xs : Archive}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (pick : a.filter (selected q) = d :: xs) (profile : Profile d xs)
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write) (allowed : d.name ∉ reserved) :
    let result := run (Frames.cache frames) fs reserved (p.write.map Member.name) (.finalize .installed)
    result = install fs p.write ∧ (∀ m ∈ p.write, result m.name = some m.node) ∧
    (∀ k, k ∉ p.write.map Member.name → result k = fs k) :=
  Proofs.Apps.Sqlar.OneDir.success dec adm hp op live pick profile fs reserved fresh allowed

end OneDir

/-! ## Implicit parents of selected directories and regular files -/

namespace Parents
open OneDir

/-- The legacy slash splitter recovers the exact admitted name from a
nonempty list of slash-free components. Admission excludes empty and dot components. -/
theorem admitted_spelling {name : String} (h : relative name) :
    Spelling name ∧ ∀ c ∈ name.splitOn "/", c ≠ "" ∧ c ≠ "." ∧ c ≠ ".." :=
  Proofs.Apps.Sqlar.Parents.admitted_spelling h

theorem parent_iff {name : String} (h : Spelling name) (k : String) :
    k ∈ parents (name.splitOn "/") ↔ name.startsWith (k ++ "/") :=
  Proofs.Apps.Sqlar.Parents.parent_iff h k

theorem planned {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (regular : Regular (a.filter (selected q))) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    p.write = a.filter (selected q) ∧ p.edit = {} ∧ effects p = packet [] [] keys ∧
      Layout old p.write (phases old keys) :=
  Proofs.Apps.Sqlar.Parents.planned dec adm hp op live regular

theorem order (old : Cache) (keys : List String) :
    let l := phases old keys
    l.mkdir.Pairwise (fun x y => x ≤ y ∧ ¬x.startsWith (y ++ "/")) ∧
    l.finalize.Pairwise (fun x y => y ≤ x ∧ ¬y.startsWith (x ++ "/")) :=
  Proofs.Apps.Sqlar.Parents.order old keys

theorem preflight {old : Cache} {ms : Archive}
    (h : Layout old ms (phases old (ms.map Member.name))) (fs : Vfs) (reserved : List String) :
    let free := FlatFiles.free fs reserved (phases old (ms.map Member.name)).top
    (free ↔ ∀ k, footprint ms k → '/' ∉ k.toList → fs k = none ∧ k ∉ reserved) ∧
      (¬free → ∀ s, run old fs reserved (ms.map Member.name) s = fs) :=
  Proofs.Apps.Sqlar.Parents.preflight h fs reserved

theorem implicit_iff {old : Cache} {ms : Archive}
    (h : Layout old ms (phases old (ms.map Member.name))) (k : String) :
    let l := phases old (ms.map Member.name)
    k ∈ l.mkdir ∧ k ∉ l.finalize ↔ footprint ms k ∧ k ∉ ms.map Member.name :=
  Proofs.Apps.Sqlar.Parents.implicit_iff h k

theorem success {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Layout old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top) :
    let result := run old fs reserved (p.write.map Member.name) (.finalize .installed)
    result = install fs p.write ∧
      (∀ k, footprint p.write k → k ∉ p.write.map Member.name → result k = some privateDir) :=
  Proofs.Apps.Sqlar.Parents.success hp h fs reserved fresh free

theorem first_write_error {old : Cache} {ms : Archive}
    (h : Layout old ms (phases old (ms.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs ms)
    (free : FlatFiles.free fs reserved (phases old (ms.map Member.name)).top)
    {m : Member} {rest : Archive} {b : ByteArray}
    (first : ms.filter Member.isFile = m :: rest) (content : m.content = .file b) (n : Nat) :
    let l := phases old (ms.map Member.name)
    let result := run old fs reserved (ms.map Member.name) (.firstWriteError n)
    result m.name = some ⟨.file (b.extract 0 n), some 384, none⟩ ∧
    (∀ k ∈ l.mkdir, result k = some privateDir) ∧
    (∀ k, k ∉ l.mkdir → k ≠ m.name → result k = fs k) :=
  Proofs.Apps.Sqlar.Parents.first_write_error h fs reserved fresh free first content n

end Parents

/-! ## Reverse-order directory finalization and CLI completion -/

namespace DirLoop
open OneDir (phases metadata Finalize privateDir)

theorem uninterrupted (old : Cache) (fs : Vfs) (reserved keys : List String) :
    run old fs reserved keys none = OneDir.run old fs reserved keys (.finalize .installed) :=
  Proofs.Apps.Sqlar.DirLoop.uninterrupted old fs reserved keys

theorem singleton (old : Cache) (fs : Vfs) (reserved keys : List String) (s : Finalize)
    {k : String} (one : (phases old keys).finalize = [k]) :
    run old fs reserved keys (some (k, s)) = OneDir.run old fs reserved keys (.finalize s) :=
  Proofs.Apps.Sqlar.DirLoop.singleton old fs reserved keys s one

theorem stop_at (old : Cache) (fs : Vfs) (before after : List String) (k : String) (s : Finalize)
    (first : k ∉ before) :
    loop old (some (k, s)) (before ++ k :: after) fs =
      metadata old s (before.foldl (metadata old .installed) fs) k :=
  Proofs.Apps.Sqlar.DirLoop.stop_at old fs before after k s first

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
    (∀ m ∈ p.write, m.isFile → result m.name = some m.node) :=
  Proofs.Apps.Sqlar.DirLoop.interrupted hp h fs reserved fresh free s split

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
      r.fs = install fs p.write ∧ r.status = 1 ∧ r.out = (stdout p).extract 0 n) :=
  Proofs.Apps.Sqlar.DirLoop.completion hp h fs reserved fresh free stop reply err faithful

end DirLoop

/-! ## One symbolic link to a selected regular file -/

namespace OneLink
open OneDir (phases)

theorem link_frame {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {m : Member} {t : String} (dec : Frames.decode? head body = some frames)
    (adm : frames.mapM Frames.Frame.archived = .ok a) (hm : m ∈ a) (link : m.content = .link t) :
    ∃ lo hi f, Frames.Span body lo f hi ∧ f.h.tag = "text" ∧ f.h.target = some t ∧
      f.h.raw = 0 ∧ f.h.packed = 0 ∧ m.row = ⟨f.name, f.h.mode, f.h.mtime, -1, .text t⟩ ∧
      Frames.cache frames m.name = some ⟨m.row.mode, m.row.mtime, .link t, f.packed⟩ :=
  Proofs.Apps.Sqlar.OneLink.link_frame dec adm hm link

theorem parent_refusal {q : Request} {a disk : Archive} {m n : Member} {t : String}
    (hm : m ∈ a) (hn : n ∈ a) (link : m.content = .link t)
    (child : n.name.startsWith (m.name ++ "/")) :
    plan q a disk = .error "invalid archive or source tree" :=
  Proofs.Apps.Sqlar.OneLink.parent_refusal hm hn link child

theorem unsafe_target {q : Request} {a disk : Archive} {m : Member} {t : String}
    (op : q.op = .extract) (hm : m ∈ a.filter (selected q)) (link : m.content = .link t)
    (bad : ¬relative t ∨ ¬∃ n ∈ a.filter (selected q), n.isFile ∧ n.name = targetName m.name t) :
    ∃ err, plan q a disk = .error err :=
  Proofs.Apps.Sqlar.OneLink.unsafe_target op hm link bad

theorem planned {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (profile : Profile (a.filter (selected q)) m t) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    p.write = a.filter (selected q) ∧ p.edit = {} ∧ effects p = packet [] [] keys ∧
    (∀ n ∈ a, ¬n.name.startsWith (m.name ++ "/")) ∧ Ready old p.write m t (phases old keys) :=
  Proofs.Apps.Sqlar.OneLink.planned dec adm hp op live profile

theorem refusal (old : Cache) (fs : Vfs) (reserved keys : List String) (s : Progress)
    (blocked : ¬FlatFiles.free fs reserved (phases old keys).top) :
    run old fs reserved keys s = fs :=
  Proofs.Apps.Sqlar.OneLink.refusal old fs reserved keys s blocked

theorem exclusive (old : Cache) (fs : Vfs) (k : String) (s : Progress)
    (existsAt : fs k ≠ none) : place old fs k s = fs :=
  Proofs.Apps.Sqlar.OneLink.exclusive old fs k s existsAt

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
    (s = .installed → result = install fs p.write) :=
  Proofs.Apps.Sqlar.OneLink.replay hp h fs reserved fresh free s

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
    (r.status = 0 → r.fs = install fs p.write ∧ r.out = stdout p) :=
  Proofs.Apps.Sqlar.OneLink.completion hp h fs reserved fresh free s reply err faithful

end OneLink

/-! ## One symbolic link followed by selected directory metadata -/

namespace MixedLink
open OneDir (phases privateDir Finalize)

theorem planned {head body : ByteArray} {frames : List Frames.Frame} {q : Request}
    {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan q a disk = .ok p) (op : q.op = .extract) (live : ¬q.dryrun)
    (profile : Profile (a.filter (selected q)) m t) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    p.write = a.filter (selected q) ∧ p.edit = {} ∧ effects p = packet [] [] keys ∧
    (∀ n ∈ a, ¬n.name.startsWith (m.name ++ "/")) ∧ Ready old p.write m t (phases old keys) :=
  Proofs.Apps.Sqlar.OneLink.mixed_planned dec adm hp op live profile

theorem handoff {old : Cache} {q : Request} {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (hp : plan q a disk = .ok p) (h : Ready old p.write m t (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top) (s : OneLink.Progress) :
    let l := phases old (p.write.map Member.name)
    let w := OneLink.prior old fs l
    let result := OneLink.run old fs reserved (p.write.map Member.name) s
    w m.name = none ∧
    (result m.name = match s with
      | .createError => none
      | .timeError => some ⟨.link t, none, none⟩
      | .installed => some m.node) ∧
    (∀ x, x ≠ m.name → result x = w x ∧ result x = pending fs p.write l x) ∧
    (∃ n ∈ p.write, n.isFile ∧ n.name = targetName m.name t ∧
      w n.name = some n.node ∧ result n.name = w n.name) ∧
    (s = .installed → result = pending fs p.write l) :=
  Proofs.Apps.Sqlar.OneLink.handoff hp h fs reserved fresh free s

theorem refusal (old : Cache) (fs : Vfs) (reserved keys : List String) (s : OneLink.Progress)
    (stop : Option (String × Finalize)) (blocked : ¬FlatFiles.free fs reserved (phases old keys).top) :
    run old fs reserved keys s stop = fs :=
  Proofs.Apps.Sqlar.MixedLink.refusal old fs reserved keys s stop blocked

theorem link_failure {old : Cache} {q : Request} {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (hp : plan q a disk = .ok p) (h : Ready old p.write m t (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top)
    (s : OneLink.Progress) (failed : s ≠ .installed) (stop : Option (String × Finalize)) :
    let l := phases old (p.write.map Member.name)
    let result := run old fs reserved (p.write.map Member.name) s stop
    result = OneLink.run old fs reserved (p.write.map Member.name) s ∧
    (∀ x ∈ l.mkdir, result x = some privateDir) :=
  Proofs.Apps.Sqlar.MixedLink.link_failure hp h fs reserved fresh free s failed stop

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
      result n.name = w n.name ∧ result n.name = some n.node) :=
  Proofs.Apps.Sqlar.MixedLink.interrupted hp h fs reserved fresh free s split

theorem success {old : Cache} {q : Request} {a disk : Archive} {p : Plan} {m : Member} {t : String}
    (hp : plan q a disk = .ok p) (h : Ready old p.write m t (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top) :
    run old fs reserved (p.write.map Member.name) .installed none = install fs p.write :=
  Proofs.Apps.Sqlar.MixedLink.success hp h fs reserved fresh free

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
    (r.status = 0 → r.fs = install fs p.write ∧ r.out = stdout p) :=
  Proofs.Apps.Sqlar.MixedLink.completion hp h fs reserved fresh free s stop reply err faithful

end MixedLink

/-! ## Ordered symbolic links after successful mkdir and non-link iterations -/

namespace LinkLoop
open OneDir (phases privateDir Finalize)
open OneLink (place Progress)
open MixedLink (pending)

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
    Ready old p.write (phases old keys) :=
  Proofs.Apps.Sqlar.LinkLoop.planned args dec adm hp op live paths

theorem selected_links {old : Cache} {ms : Archive} {l : OneDir.Phases} (h : Ready old ms l) :
    links old (ms.map Member.name) = (ms.filter fun m => m.content matches .link _).map Member.name :=
  Proofs.Apps.Sqlar.LinkLoop.selected_links h

theorem stop_at (old : Cache) (fs : Vfs) (before after : List String) (k : String) (s : Progress)
    (first : k ∉ before) :
    loop old (some (k, s)) (before ++ k :: after) fs = place old (loop old none before fs) k s :=
  Proofs.Apps.Sqlar.LinkLoop.stop_at old fs before after k s first

theorem initial {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Ready old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (fresh : Fresh fs p.write) (x : String) :
    let keys := p.write.map Member.name
    prior old fs keys x = if x ∈ links old keys then none else pending fs p.write (phases old keys) x :=
  Proofs.Apps.Sqlar.LinkLoop.initial hp h fs fresh x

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
    (∀ x ∈ (phases old keys).mkdir, result x = some privateDir) :=
  Proofs.Apps.Sqlar.LinkLoop.interrupted hp h fs reserved fresh free s dirs split

theorem handoff {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Ready old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (fresh : Fresh fs p.write) :
    let keys := p.write.map Member.name
    loop old none (links old keys) (prior old fs keys) = pending fs p.write (phases old keys) :=
  Proofs.Apps.Sqlar.LinkLoop.handoff hp h fs fresh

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
    (∀ x, x ∉ (phases old keys).finalize → result x = w x ∧ result x = install fs p.write x) :=
  Proofs.Apps.Sqlar.LinkLoop.directory_stop hp h fs reserved fresh free s split

theorem success {old : Cache} {q : Request} {a disk : Archive} {p : Plan}
    (hp : plan q a disk = .ok p) (h : Ready old p.write (phases old (p.write.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs p.write)
    (free : FlatFiles.free fs reserved (phases old (p.write.map Member.name)).top) :
    run old fs reserved (p.write.map Member.name) none none = install fs p.write :=
  Proofs.Apps.Sqlar.LinkLoop.success hp h fs reserved fresh free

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
    (r.status = 0 → r.fs = install fs p.write ∧ r.out = stdout p) :=
  Proofs.Apps.Sqlar.LinkLoop.completion args dec adm hp op live paths fs reserved fresh free stop dirs reply err faithful

theorem no_links (old : Cache) (fs : Vfs) (reserved keys : List String)
    (empty : links old keys = []) (dirs : Option (String × Finalize)) :
    run old fs reserved keys none dirs = DirLoop.run old fs reserved keys dirs :=
  Proofs.Apps.Sqlar.LinkLoop.no_links old fs reserved keys empty dirs

theorem singleton (old : Cache) (fs : Vfs) (reserved keys : List String)
    {k : String} (one : links old keys = [k]) (s : Progress) (dirs : Option (String × Finalize)) :
    let stop := match s with | .installed => none | _ => some (k, s)
    run old fs reserved keys stop dirs = MixedLink.run old fs reserved keys s dirs :=
  Proofs.Apps.Sqlar.LinkLoop.singleton old fs reserved keys one s dirs

end LinkLoop

/-! ## Ordered directory creation before any member installation -/

namespace MkdirLoop
open OneDir (phases mkdir privateDir)

theorem blocked (old : Cache) (fs : Vfs) (reserved keys : List String)
    (stop : Option (String × Progress)) (bad : ¬FlatFiles.free fs reserved (phases old keys).top) :
    run old fs reserved keys stop = .error fs := by simp [run, bad]

theorem layout {old : Cache} {ms : Archive}
    (h : LinkLoop.Ready old ms (phases old (ms.map Member.name))) :
    let dirs := (phases old (ms.map Member.name)).mkdir
    dirs.Nodup ∧ dirs.Pairwise (fun x y => x ≤ y ∧ ¬x.startsWith (y ++ "/")) ∧
    (∀ k, k ∈ dirs ↔ footprint ms k ∧ ∀ m ∈ ms, m.name = k → m.content = .directory) :=
  Proofs.Apps.Sqlar.MkdirLoop.layout h

theorem parents_before {old : Cache} {ms : Archive}
    (h : LinkLoop.Ready old ms (phases old (ms.map Member.name)))
    (paths : ∀ m ∈ ms, Parents.Spelling m.name)
    {before after : List String} {k x : String}
    (split : (phases old (ms.map Member.name)).mkdir = before ++ k :: after)
    (parent : k.startsWith (x ++ "/")) : x ∈ before :=
  Proofs.Apps.Sqlar.MkdirLoop.parents_before h paths split parent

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
    (∀ m ∈ ms, m.content ≠ .directory → partialFs m.name = none) :=
  Proofs.Apps.Sqlar.MkdirLoop.interrupted h fs reserved fresh free s split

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
    FlatFiles.report partialFs p reply none = ⟨partialFs, .empty, 1⟩ :=
  Proofs.Apps.Sqlar.MkdirLoop.stopped args dec adm hp op live paths fs reserved fresh free s split failed next

theorem handoff {old : Cache} {ms : Archive}
    (h : LinkLoop.Ready old ms (phases old (ms.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs ms)
    (free : FlatFiles.free fs reserved (phases old (ms.map Member.name)).top) :
    let keys := ms.map Member.name
    let dirs := (phases old keys).mkdir
    let made := dirs.foldl mkdir fs
    run old fs reserved keys none = .ok made ∧
    (∀ x, made x = if x ∈ dirs then some privateDir else fs x) ∧
    (LinkLoop.regular old keys).foldl (OneDir.file old .installed) made = LinkLoop.prior old fs keys :=
  Proofs.Apps.Sqlar.MkdirLoop.handoff h fs reserved fresh free

end MkdirLoop

/-! ## Non-link member visits between mkdir and link creation -/

namespace MemberLoop
open OneDir (phases file mkdir privateDir)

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
    ks = ((a.filter (selected c.q)).filter fun m => !(m.content matches .link _)).map Member.name :=
  Proofs.Apps.Sqlar.MemberLoop.planned args dec adm hp op live paths

theorem directory_visit {old : Cache} {ms : Archive} {l : OneDir.Phases}
    (h : LinkLoop.Ready old ms l) {m : Member} (hm : m ∈ ms) (dir : m.content = .directory)
    (s : OneFile.Progress) (fs : Vfs) :
    m.name ∈ order old (ms.map Member.name) ∧ file old s fs m.name = fs :=
  Proofs.Apps.Sqlar.MemberLoop.directory_visit h hm dir s fs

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
    (∀ x, x ∉ before → x ≠ k → state x = made x) :=
  Proofs.Apps.Sqlar.MemberLoop.interrupted h unique fs reserved fresh free e split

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
    r.fs = state ∧ r.status = 1 ∧ r.out = .empty :=
  Proofs.Apps.Sqlar.MemberLoop.stopped args dec adm hp op live paths fs reserved fresh free e split failed next

theorem handoff {old : Cache} {ms : Archive}
    (h : LinkLoop.Ready old ms (phases old (ms.map Member.name)))
    (fs : Vfs) (reserved : List String) (fresh : Fresh fs ms)
    (free : FlatFiles.free fs reserved (phases old (ms.map Member.name)).top) :
    let keys := ms.map Member.name
    (MkdirLoop.run old fs reserved keys none).bind (run old keys none) =
      .ok (LinkLoop.prior old fs keys) :=
  Proofs.Apps.Sqlar.MemberLoop.handoff h fs reserved fresh free

end MemberLoop

/-! ## Extraction from an accepted packet through CLI reporting -/

namespace Extraction
open OneDir (phases)

/-- The host supplies progress in reached loops. Clean completion must
rule out every install stop. Nonzero status alone cannot locate a stop. -/
theorem replay {argv : List String} {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {p : Plan} (args : Accepted argv c)
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a [] = .ok p) (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (paths : ∀ n ∈ a.filter (selected c.q), Parents.Spelling n.name)
    (fs : Vfs) (reserved : List String) (s : Stops) (reply : Option UInt32) (err : Option Nat) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    let free := FlatFiles.free fs reserved (phases old keys).top
    let outcome := first free s reply err
    let r := run old fs reserved p s reply err
    (free → Fresh fs p.write) → Valid old keys outcome →
    (reply = some 0 → free ∧ s = {}) →
    p.write = a.filter (selected c.q) ∧ effects p = packet [] [] keys ∧
    r = expected old fs p outcome ∧ (r.status = 0 ↔ outcome = .success) :=
  Proofs.Apps.Sqlar.Extraction.replay args dec adm hp op live paths fs reserved s reply err

end Extraction

/-! ## Bounded extraction completion record -/

namespace Receipt

/-- All bytes are accounted for. Each position decodes to precisely
the phase and key at that position of the required schedule. -/
theorem check_iff (rows : Array String) (vs : List Visit) (wire : ByteArray) :
    check rows vs wire ↔ wire.size = extent vs ∧ wire.extract 0 4 = "SXI1".toUTF8 ∧
      wire[wire.size - 1]? = some 0 ∧
      ∀ i v, vs[i]? = some v → visit? rows wire i = some v :=
  Proofs.Apps.Sqlar.Receipt.check_iff rows vs wire

/-- At most 64 contributed directories, one top, one member or link
and one finalization per selected row. No bound depends on peer bytes. -/
theorem extent_bound (old : Cache) (ms : Archive) :
    extent (schedule old (ms.map Member.name)) ≤ 5 + 268 * ms.length :=
  Proofs.Apps.Sqlar.Receipt.extent_bound old ms

/-- For a nonempty selection even clean EOF and exit zero require
a matching record. No honesty premise is needed for this check. -/
theorem gate_iff (frames : List Frames.Frame) (p : Plan) (wire : ByteArray)
    (child : Option UInt32) :
    gate frames p wire child = some 0 ↔ child = some 0 ∧
      (p.write = [] ∨ check (names frames) (schedule (Frames.cache frames) (p.write.map Member.name)) wire) :=
  Proofs.Apps.Sqlar.Receipt.gate_iff frames p wire child

/-- Derive the clean-completion premise of Extraction.replay from
the checked record and truthful per-key returns. Empty plans skip it. -/
theorem replay {argv : List String} {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {p : Plan} (args : Accepted argv c)
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a [] = .ok p) (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (paths : ∀ n ∈ a.filter (selected c.q), Parents.Spelling n.name)
    (fs : Vfs) (reserved : List String) (s : Extraction.Stops)
    (wire : ByteArray) (child : Option UInt32) (err : Option Nat) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    let free := FlatFiles.free fs reserved (OneDir.phases old keys).top
    let reply := gate frames p wire child
    let outcome := Extraction.first free s reply err
    let r := Extraction.run old fs reserved p s reply err
    (free → Fresh fs p.write) → Extraction.Valid old keys outcome →
    (reply = some 0 → ¬p.write.isEmpty → Honest (names frames) wire fs reserved s) →
    (reply = some 0 → child = some 0 ∧ free ∧ s = {}) ∧
    r = Extraction.expected old fs p outcome ∧ (r.status = 0 ↔ outcome = .success) :=
  Proofs.Apps.Sqlar.Receipt.replay args dec adm hp op live paths fs reserved s wire child err

/-- Each selected member carries name admission. All filesystem, receipt
and process observations and premises are the same as in `replay`. -/
theorem replay_admitted {argv : List String} {c : Call} {head body : ByteArray} {frames : List Frames.Frame}
    {a : Archive} {p : Plan} (args : Accepted argv c)
    (dec : Frames.decode? head body = some frames) (adm : frames.mapM Frames.Frame.archived = .ok a)
    (hp : plan c.q a [] = .ok p) (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (fs : Vfs) (reserved : List String) (s : Extraction.Stops)
    (wire : ByteArray) (child : Option UInt32) (err : Option Nat) :
    let old := Frames.cache frames
    let keys := p.write.map Member.name
    let free := FlatFiles.free fs reserved (OneDir.phases old keys).top
    let reply := gate frames p wire child
    let outcome := Extraction.first free s reply err
    let r := Extraction.run old fs reserved p s reply err
    (free → Fresh fs p.write) → Extraction.Valid old keys outcome →
    (reply = some 0 → ¬p.write.isEmpty → Honest (names frames) wire fs reserved s) →
    (reply = some 0 → child = some 0 ∧ free ∧ s = {}) ∧
    r = Extraction.expected old fs p outcome ∧ (r.status = 0 ↔ outcome = .success) :=
  replay args dec adm hp op live (fun m _ => (Parents.admitted_spelling m.valid.1).1)
    fs reserved s wire child err

end Receipt

/-! ## Archive and source snapshots used for extraction and completion -/

namespace Handoff

/-- The accepted pair discharges the decode, admission and plan premises
of Receipt.replay. Extraction requires an empty source snapshot. -/
theorem prepare_iff {c : Call} (op : c.q.op = .extract) (ah ab sh sb : ByteArray)
    (fs : List Frames.Frame) (a : Archive) (p : Plan) :
    prepare? c ah ab sh sb = some ⟨fs, a, p⟩ ↔
      Frames.decode? ah ab = some fs ∧ fs.mapM Frames.Frame.archived = .ok a ∧
      Frames.sources? c.input sh sb = some [] ∧ plan c.q a [] = .ok p :=
  Proofs.Apps.Sqlar.Handoff.prepare_iff op ah ab sh sb fs a p

/-- Normalization preserves wire order including unselected rows. The
full dictionary and cache agree, hence both paths use the same keys. -/
theorem planned {c : Call} {ah ab sh sb : ByteArray} {fs : List Frames.Frame} {a : Archive}
    {p : Plan} (op : c.q.op = .extract) (live : ¬c.q.dryrun)
    (ok : prepare? c ah ab sh sb = some ⟨fs, a, p⟩) :
    let chosen := a.filter (selected c.q)
    let keys := chosen.map Member.name
    Frames.Snapshot ah ab fs ∧ Frames.Snapshot sh sb [] ∧ Tree a ∧
    fs.map Frames.Frame.archived = a.map Except.ok ∧
    Receipt.names fs = (a.map Member.name).toArray ∧ Frames.cache fs = cache a ∧
    p.write = chosen ∧ p.edit = {} ∧ effects p = packet [] [] keys ∧
    p.lines = (if c.q.verbose then keys else []) ∧
    Receipt.schedule (Frames.cache fs) (p.write.map Member.name) = Receipt.schedule (cache a) keys :=
  Proofs.Apps.Sqlar.Handoff.planned op live ok

/-- An independently admitted archive can replace the received one
exactly when all five columns agree in order, including stored bytes. -/
theorem reference_iff {c : Call} {ah ab sh sb : ByteArray} {fs : List Frames.Frame}
    {a : Archive} {p : Plan} (op : c.q.op = .extract)
    (ok : prepare? c ah ab sh sb = some ⟨fs, a, p⟩) {reference : Archive} (tree : Tree reference) :
    prepare? c ah ab sh sb = some ⟨fs, reference, p⟩ ↔
      Native.projection a = Native.projection reference :=
  Proofs.Apps.Sqlar.Handoff.reference_iff op ok tree

end Handoff
end Silmaril.Apps.Sqlar
