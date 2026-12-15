module

public import Silmaril.Apps.Sqlar.Extraction
import Silmaril.Proofs.Apps.Sqlar.MkdirLoop
import Silmaril.Proofs.Apps.Sqlar.MemberLoop
import Silmaril.Proofs.Apps.Sqlar.LinkLoop
import Silmaril.Proofs.Apps.Sqlar.DirLoop
import Silmaril.Proofs.Apps.Sqlar.FlatFiles

public section
namespace Silmaril.Proofs.Apps.Sqlar.Extraction
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar Silmaril.Apps.Sqlar.Extraction
open Silmaril.Apps.Sqlar.OneDir (phases)

private theorem cut {ks : List String} {k : String} (hit : k ∈ ks) :
    ∃ after, ks = before ks k ++ k :: after ∧ k ∉ before ks k := by
  induction ks with
  | nil => simp at hit
  | cons x xs ih =>
    by_cases eq : x = k
    · subst x
      exact ⟨xs, by simp [before], by simp [before]⟩
    obtain ⟨after, split, absent⟩ := ih ((List.mem_cons.mp hit).resolve_left (Ne.symm eq))
    have pre : before (x :: xs) k = x :: before xs k := by simp [before, eq]
    exact ⟨after, by rw [pre, List.cons_append, ← split], by simp [pre, Ne.symm eq, absent]⟩

private theorem failed (w : Vfs) (p : Plan) {reply : Option UInt32} (bad : reply ≠ some 0)
    (err : Option Nat) : FlatFiles.report w p reply err = ⟨w, .empty, 1⟩ := by
  obtain ⟨same, _, status, _⟩ := FlatFiles.completion w p reply err
  obtain ⟨code, out⟩ := status bad
  generalize FlatFiles.report w p reply err = r at same code out ⊢
  cases r
  simp only at same code out
  rw [same, out, code]

private theorem composed {old : Cache} {q : Request} {a : Archive} {p : Plan}
    (hp : plan q a [] = .ok p)
    (h : LinkLoop.Ready old p.write (phases old (p.write.map Member.name)))
    (unique : (MemberLoop.order old (p.write.map Member.name)).Nodup)
    (fs : Vfs) (reserved : List String) (s : Stops) (reply : Option UInt32) (err : Option Nat) :
    let keys := p.write.map Member.name
    let free := FlatFiles.free fs reserved (phases old keys).top
    let outcome := first free s reply err
    (free → Fresh fs p.write) → Extraction.Valid old keys outcome →
    (reply = some 0 → free ∧ s = {}) →
    run old fs reserved p s reply err = Extraction.expected old fs p outcome := by
  intro keys free outcome fresh valid faithful
  unfold outcome at valid ⊢
  change FlatFiles.report (state old fs reserved keys s) p reply err = _
  by_cases ok : free
  swap
  · have bad : reply ≠ some 0 := fun clean => ok (faithful clean).1
    have blocked : MkdirLoop.run old fs reserved keys s.mkdir = .error fs := by
      simp [MkdirLoop.run, show ¬FlatFiles.free fs reserved (phases old keys).top from ok]
    simp [state, blocked, Except.bind, first, ok, Extraction.expected, failed _ _ bad]
  have vacant := fresh ok
  have fail : s ≠ {} → reply ≠ some 0 := fun stopped clean => stopped (faithful clean).2
  obtain ⟨mk, member, link, dirs⟩ := s
  cases mk with
  | some visit =>
    obtain ⟨k, e⟩ := visit
    simp [first, ok, Extraction.Valid] at valid
    obtain ⟨_, split, _⟩ := cut valid
    have stop := (MkdirLoop.interrupted h fs reserved vacant ok e split).1
    rw [failed _ _ (fail (by simp))]
    simp [first, ok, Extraction.expected, state, keys, stop, Except.bind]
  | none =>
    cases member with
    | some visit =>
      obtain ⟨k, e⟩ := visit
      simp [first, ok, Extraction.Valid] at valid
      obtain ⟨_, split, _⟩ := cut valid.1
      have stop := (MemberLoop.interrupted h unique fs reserved vacant ok e split).1
      rw [failed _ _ (fail (by simp))]
      simp [first, ok, Extraction.expected, state, keys, stop]
    | none =>
      have entered : state old fs reserved keys ⟨none, none, link, dirs⟩ =
          LinkLoop.run old fs reserved keys link dirs := by
        unfold state LinkLoop.run
        rw [MemberLoop.handoff h fs reserved vacant ok, ite_eq_left ok]
      rw [entered]
      cases link with
      | some visit =>
        obtain ⟨k, e⟩ := visit
        simp [first, ok, Extraction.Valid] at valid
        obtain ⟨_, split, _⟩ := cut valid
        have stop := (LinkLoop.interrupted hp h fs reserved vacant ok e dirs split).1
        rw [failed _ _ (fail (by simp)), stop]
        simp [first, ok, Extraction.expected, keys]
      | none =>
        cases dirs with
        | some visit =>
          obtain ⟨k, e⟩ := visit
          simp [first, ok, Extraction.Valid] at valid
          obtain ⟨after, split, absent⟩ := cut valid
          have stop := DirLoop.stop_at old (MixedLink.pending fs p.write (phases old keys))
            _ after k e absent
          rw [← split] at stop
          rw [failed _ _ (fail (by simp))]
          unfold LinkLoop.run
          rw [ite_eq_left ok, LinkLoop.handoff hp h fs vacant]
          simp [first, ok, Extraction.expected, stop, keys]
        | none =>
          rw [LinkLoop.success hp h fs reserved vacant ok]
          by_cases clean : reply = some 0
          · cases err <;> simp [first, ok, clean, Extraction.expected, FlatFiles.report, completedOutput?]
          · simp [first, ok, clean, Extraction.expected, failed _ _ clean]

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
    (free → Fresh fs p.write) → Extraction.Valid old keys outcome →
    (reply = some 0 → free ∧ s = {}) →
    p.write = a.filter (selected c.q) ∧ effects p = packet [] [] keys ∧
    r = Extraction.expected old fs p outcome ∧ (r.status = 0 ↔ outcome = .success) := by
  intro old keys free outcome r fresh valid faithful
  obtain ⟨h, unique, pkt, _⟩ := MemberLoop.planned args dec adm hp op live paths
  have exactResult : r = Extraction.expected old fs p outcome :=
    composed hp h unique fs reserved s reply err fresh valid faithful
  have write := (LinkLoop.planned args dec adm hp op live paths).2.2.2.1
  refine ⟨write, pkt, exactResult, ?_⟩
  rw [exactResult]
  cases outcome <;> simp [Extraction.expected]

end Silmaril.Proofs.Apps.Sqlar.Extraction
