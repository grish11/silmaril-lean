module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Holes

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open ExtensionRace (run Fault actions)
open ExtensionRace.WithFutex (profile sync)

variable {A : Interface.{0, 0}} {T Q F : Type} {M : ExtensionRace.Profile A T F}
    {P : Control.Program (Extension.sum x86Interface A) T Q} {e : XEvent T}

abbrev Offered (P : Control.Program (Extension.sum x86Interface A) T Q) (e : XEvent T) :=
  ∃ q t c r q', P.issue q t (.inl c) r q' ∧ Control.Observes t c r e

theorem offered {x y es} (h : Visible.Runs (run M P) x es y) (mem : .inl e ∈ es) : Offered P e := by
  obtain ⟨_, runs, rfl⟩ := h
  induction runs with
  | refl => cases mem
  | @stepL _ z _ _ _ hz _ ih =>
    cases z with
    | silent | env => exact ih mem
    | effect t f =>
      rcases List.mem_cons.mp mem with eq | more
      · subst f
        obtain ⟨c, r, offer, ans⟩ := hz.1
        cases c with
        | inl c => exact ⟨_, t, c, r, _, offer, (M.plain ans).1⟩
        | inr c => exact ans.elim
      · exact ih more

theorem no_error {n} {req : MemRequest n 0 64 Unit X86AccessDescriptor} {t e s u} :
    ¬ M.model.base.handle t (.read n 0 req) (.error ()) e s u := by
  intro h
  cases (M.plain h).1

variable [DecidableEq T]

theorem no_cross {q : Q} {m : Mem} {p : RaceUB.Policy} {edges : ExtensionRace.Edges T F}
    (ok : ∀ e f, Offered P e → Offered P f → RaceUB.conflicts p e f = true → e.thread = f.thread) :
    ¬ Fault M edges p P q m := by
  rintro ⟨pre, _, _, _, _, _, f, _, path, _, issue, obs, _, bad⟩
  obtain ⟨before, e, between, split, clash, ne⟩ := (RaceUB.detects_iff ..).mp bad
  have mem : RaceUB.Action.mem e ∈ actions edges pre := by rw [split]; simp
  obtain ⟨g, hg, eq⟩ := List.mem_filterMap.mp mem
  have plain : Sum.inl e ∈ pre := by
    cases g with
    | inl v => cases eq; exact hg
    | inr v => cases h : edges v <;> simp [h] at eq
  exact ne (RaceUB.hb_same_thread between (ok _ _ (offered path plain) ⟨_, _, _, _, _, issue, obs⟩ clash))

variable {b : RaceLadder.Model} {q : Nat} {m : Mem} {p : RaceUB.Policy}

theorem alias_safe : ¬ Fault (profile Bool b) sync p aliasClient q m := by
  apply no_cross
  rintro _ _ ⟨_, _, _, _, _, a, ea⟩ ⟨_, _, _, _, _, c, ec⟩ _
  cases a; cases c; cases ea; cases ec; rfl

theorem hole_safe {accept : Bool} (no : accept = false ∨ p = .writesOnly) :
    ¬ Fault (profile Bool b) sync p (holeClient accept) q m := by
  apply no_cross
  rintro _ _ ⟨_, _, _, _, _, a, ea⟩ ⟨_, _, _, _, _, c, ec⟩ clash
  cases a <;> cases c <;> cases ea <;> cases ec
  all_goals first | rfl | simp_all [RaceUB.conflicts, RaceUB.Policy.matches, RaceUB.writes]

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Proofs
