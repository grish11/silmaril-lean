module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Offers

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open ExtensionRace (run Fault actions)
open ExtensionRace.WithFutex (profile sync Separated)
open Handoff (key start)

variable {b : RaceLadder.Model} {accept : Bool} {p : RaceUB.Policy}

private theorem separated : Separated (· = key) (holeClient accept) := by
  constructor
  · intro _ _ _ _ _ _ issue obs x hx a ha hit
    subst a
    change 4 ≤ x ∧ x < 8 at hit
    cases issue <;> cases obs
    · change 0 ≤ x ∧ x < 1 at hx; omega
    · change 0 ≤ x ∧ x < 2 at hx; omega
  · intro _ _ _ _ _ issue
    cases issue; rfl

abbrev L (b : RaceLadder.Model) (accept : Bool) := run (profile Bool b) (holeClient accept)

private theorem redirect {x y zs} (path : (L b accept).MTr x zs y) (init : x.1 ≤ 2)
    (no : ∀ e ∈ Visible.events zs, ¬ needs 1 e) (other : Bool) :
    (L b other).MTr x zs y ∧ y.1 ≤ 2 := by
  induction path with
  | refl => exact ⟨.refl, init⟩
  | @stepL x z v zs y hz _ ih =>
    cases z with
    | silent => exact hz.1.1.elim
    | env =>
      obtain ⟨rest, last⟩ := ih (hz.1.1 ▸ init) no
      exact ⟨.stepL hz rest, last⟩
    | effect t e =>
      obtain ⟨c, r, offer, ans⟩ := hz.1
      have first : ¬ needs 1 e := no e (.head _)
      have pair : (holeClient other).issue x.1 t c r v.1 ∧ v.1 ≤ 2 := by
        generalize x.1 = q, v.1 = q' at offer ⊢
        cases offer with
        | fast => exact ⟨.fast, by decide⟩
        | write => exact ⟨.write, by decide⟩
        | read =>
          cases e with
          | inr => exact ans.elim
          | inl e =>
            cases ((profile Bool b).plain ans).1
            exact (first (by change 0 ≤ 1 ∧ 1 < 2; decide)).elim
      obtain ⟨rest, last⟩ := ih pair.2 (fun _ mem => no _ (.tail _ mem))
      exact ⟨.stepL ⟨⟨_, _, pair.1, ans⟩, trivial⟩ rest, last⟩

theorem actual {s q es} (h : Visible.Runs (L b accept) (0, (profile Bool b).initial start) es (q, s)) :
    q ≤ 2 ∧ RaceUB.clean .conflict [] (actions sync es) = true ∧
      ∀ other, Visible.Runs (L b other) (0, (profile Bool b).initial start) es (q, s) := by
  have miss : ∀ e ∈ es, ¬ supplies 1 e := by
    intro e mem
    cases e with
    | inr => exact id
    | inl e =>
      obtain ⟨_, _, _, _, _, issue, obs⟩ := offered h mem
      cases issue <;> cases obs
      · change ¬ (0 ≤ 1 ∧ 1 < 1); decide
      · exact id
  have no := (unmapped (show start 1 = none from rfl) miss h).1
  obtain ⟨zs, runs, rfl⟩ := h
  have all := redirect runs (by change 0 ≤ 2; decide) no
  have err := (all false).1
  refine ⟨(all false).2, ?_, fun other => ⟨_, (all other).1, rfl⟩⟩
  exact (ExtensionRace.clean_or_fault (P := holeClient false) ⟨_, err, rfl⟩).resolve_right
    (hole_safe (.inl rfl))

private theorem sc_fault : Fault (profile Bool .sc) sync .conflict (holeClient true) 0 start := by
  let m := AtomicWord.put start key 1
  let es : List (XEvent Bool ⊕ AtomicWord.WithFutex.Extra Bool) :=
    [.inr (.inl ⟨false, AtomicWord.fast key, 0⟩), .inl (.store false 0 [1])]
  have path : Visible.Runs (L .sc true) (0, (profile Bool .sc).initial start) es
      (2, writeMem m 0 [1], Futex.empty) := by
    refine ⟨es.map (.effect false), .stepL (s2 := (1, m, Futex.empty)) ?_ (.single _ ?_), rfl⟩
    · exact ⟨⟨_, _, Hole.fast, rfl, AtomicWord.sc_iff.mpr ⟨rfl, AtomicWord.read_put .., rfl⟩,
        rfl⟩, trivial⟩
    · exact ⟨⟨_, _, Hole.write, rfl, ⟨.store _ _ rfl _ _, rfl, rfl, rfl⟩, rfl⟩, trivial⟩
  let val : ReadResult 2 0 := ⟨fun _ => 1, Fin.elim0⟩
  exact ⟨es, 2, _, true, _, _, .load true 0 [1, 1], 3, path, rfl, Hole.read (.ok val) (.inl rfl),
    .load _ _ rfl _, by decide, by decide⟩

theorem issue_iff :
    Fault (profile Bool b) sync p (holeClient accept) 0 start ↔ accept = true ∧ p = .conflict := by
  constructor
  · intro h
    cases accept with
    | false => exact (hole_safe (.inl rfl) h).elim
    | true =>
      cases p with
      | writesOnly => exact (hole_safe (.inr rfl) h).elim
      | conflict => exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    have tso := ExtensionRace.fault_mono ExtensionSimulation.WithFutex.sc_tso_replay sc_fault
    cases b with
    | sc => exact sc_fault
    | tso => exact tso
    | ra => exact ExtensionRace.fault_mono (ExtensionSimulation.WithFutex.tso_ra_replay separated) tso

theorem hole_checked_iff {q es u} :
    ExtensionRace.WithFutex.Checked b p (holeClient accept) 0 q start es u ↔
      (accept = true ∧ p = .conflict) ∨ ExtensionRace.Runs (profile Bool .sc) (holeClient false) 0 q start es u := by
  have drf := ExtensionSimulation.WithFutex.drf_iff (q := 0) (q' := q) (es := es) (b := b)
    (m := start) (u := u) (separated (accept := false)) (hole_safe (.inl rfl))
  constructor
  · rintro (fault | ⟨_, s, path, done⟩)
    · exact .inl (issue_iff.mp fault)
    · exact .inr (drf.mp ⟨s, (actual path).2.2 false, done⟩)
  · rintro (fault | h)
    · exact .inl (issue_iff.mpr fault)
    · obtain ⟨s, path, done⟩ := drf.mpr h
      exact ExtensionRace.base_to_checked ⟨s, (actual path).2.2 accept, done⟩

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Proofs
