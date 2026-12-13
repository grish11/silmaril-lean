module

public import Silmaril.Apps.Sqlar.Defs
import Silmaril.Cli.Args.Thms

public section
namespace Silmaril.Proofs.Apps.Sqlar
open Silmaril.Apps.Sqlar Silmaril.Formats.Sqlite.Sqlar

private theorem choose_iff (sh : Bool) (ops : List Op) (op : Op) :
    choose sh ops = .ok op ↔ ops = [op] ∨ (ops = [] ∧ sh = false ∧ op = .insert) := by
  cases ops with
  | nil => cases sh <;> simp [choose, eq_comm]
  | cons hd tl => cases tl <;> simp [choose]

theorem translate_iff (sh : Bool) (m : Cli.Matches) (c : Call) :
    translate sh m = .ok c ↔ Translates sh m c := by
  constructor
  · intro h
    cases hc : choose sh (modes m) with
    | error e => simp [translate, hc] at h
    | ok op =>
      have ho := (choose_iff ..).mp hc
      cases hp : m.str? (if sh then "file" else "archive") with
      | none => simp [translate, hc, hp] at h
      | some path =>
        simp [translate, hc, hp] at h
        unfold Translates
        grind [call]
  · rintro ⟨ho, hp, hn, hr, hs, ha, he⟩
    have hc := (choose_iff ..).mpr ho
    simp [translate, hc, hp, ← he, hn, hr, ha]
    grind

private theorem dispatch_iff (sh : Bool) (out : Cli.Outcome) (c : Call) :
    dispatch sh out = .run c ↔ ∃ m, out = .run m ∧ Translates sh m c := by
  cases out <;> simp [dispatch, ← translate_iff]
  grind

theorem parse_iff (argv : List String) (c : Call) :
    parse argv = .run c ↔ Accepted argv c := by
  let sh := dialect argv
  have hv : (grammar sh).version = none := by cases sh <;> rfl
  change dispatch sh (Cli.interpret (grammar sh) (fun _ => none) (words argv)) = .run c ↔ _
  rw [dispatch_iff]
  constructor
  · rintro ⟨m, hm, ht⟩
    unfold Cli.interpret at hm
    cases hf : Cli.scan (grammar sh) (words argv) with
    | error err => cases err; simp [hf, Cli.Outcome.ofLocated] at hm
    | ok fs =>
      obtain ⟨f, rest, rfl, hs⟩ := Cli.scan_eq_ok_iff.mp hf
      cases hp : Cli.helpPath (f :: rest) [] <;> simp [hf, hp, hv] at hm
      exact ⟨f, rest, m, hs, hp, hm, ht⟩
  · rintro ⟨f, rest, m, hs, hp, hm, ht⟩
    have hf := Cli.scan_eq_ok_iff.mpr ⟨f, rest, rfl, hs⟩
    refine ⟨m, ?_, ht⟩
    simpa [Cli.interpret, sh, hf, hp, hv] using hm

theorem native_only_list {argv : List String} {c : Call}
    (h : Accepted argv c) (hn : c.native) : c.q.op = .list := by
  obtain ⟨_, _, m, _, _, _, _, _, _, _, _, ha, he⟩ := h
  rw [he] at hn
  exact ha.1 hn

theorem dialect_policy {argv : List String} {c : Call} (h : Accepted argv c) :
    c.q.shell = dialect argv ∧
    (c.q.shell → c.compress) ∧ (¬c.q.shell → ¬c.q.dryrun ∧ c.q.glob) ∧
    (c.q.op = .remove → c.q.names ≠ []) := by
  obtain ⟨_, _, m, _, _, _, _, _, _, _, hs, _, he⟩ := h
  have hr : c.q.op = .remove → c.q.names ≠ [] := fun ho => hs (by simp [needsNames, ho])
  refine ⟨?_, ?_, ?_, hr⟩ <;> rw [he] <;> cases dialect argv <;> simp [call]

end Silmaril.Proofs.Apps.Sqlar
