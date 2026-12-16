module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Offers

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open ExtensionRace (run Runs)
open ExtensionRace.WithFutex (profile Checked)
open Handoff (key start)

private theorem stale_ra :
    Runs (profile Bool .ra) aliasClient 0 2 start stale (AtomicWord.put start key 1) := by
  let m := RA.initial (T := Bool) start
  let e : AtomicWord.Event Bool := ⟨false, AtomicWord.fast key, 0⟩
  let s := AtomicWord.commit m e 1
  let src : RA.View := fun _ => 0
  let u := RA.load s true 4 [0] src
  have atom : AtomicWord.ra false (AtomicWord.fast key) 0 e m s :=
    ⟨rfl, AtomicWord.read_put .., (AtomicWord.ready_initial key start).1 false, 1, rfl, by decide, rfl⟩
  have load : RA.Step s (.load true 4 [0]) u := by
    refine .load _ _ _ _ src ?_ ?_
    · rfl
    · intro x _
      exact ⟨le_refl 0, Nat.zero_le _⟩
  let val : ReadResult 1 0 := ⟨fun _ => 0, Fin.elim0⟩
  refine ⟨(u, Futex.empty), ⟨[.effect false (.inr (.inl e)), .effect true (.inl (.load true 4 [0]))],
    .stepL (s2 := (1, s, Futex.empty)) ?_ (.single _ ?_), rfl⟩, ?_⟩
  · exact ⟨⟨_, _, Alias.fast, rfl, atom, rfl⟩, trivial⟩
  · exact ⟨⟨_, _, Alias.read (.ok val), rfl, ⟨.load _ _ rfl val, load⟩, rfl⟩, trivial⟩
  · exact (RA.load_frame load).2.trans (AtomicWord.ra_update atom).2

private abbrev L := run (profile Bool .sc) aliasClient

private theorem peel {x y e es} (h : Visible.Runs L x (e :: es) y) :
    ∃ t v, L.Tr x (.effect t e) v ∧ Visible.Runs L v es y := by
  obtain ⟨zs, path, he⟩ := h
  cases zs with
  | nil => cases he
  | cons z zs =>
    obtain ⟨v, first, more⟩ := Cslib.LTS.MTr.cons_iff.mp path
    cases z with
    | silent => exact first.1.1.elim
    | env => exact first.1.2.1.elim
    | effect t f =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      exact ⟨t, v, first, zs, more, rfl⟩

private theorem stale_not_sc {u : Mem} : ¬ Runs (profile Bool .sc) aliasClient 0 2 start stale u := by
  rintro ⟨s, path, _⟩
  obtain ⟨_, v, first, rest⟩ := peel path
  obtain ⟨_, _, second, _⟩ := peel rest
  obtain ⟨c, r, _, ans⟩ := first.1
  have set : v.2.1 4 = some 1 := by
    rcases c with _ | (c | _)
    · exact ans.elim
    · obtain ⟨eq, upd⟩ := AtomicWord.sc_iff.mp ans.2.1
      cases eq
      rw [upd.2]
      rfl
    · exact ans.elim
  obtain ⟨c, r, _, ans⟩ := second.1
  cases c with
  | inr => exact ans
  | inl c =>
    have get {m w : Mem} (h : SCStep m (.load true 4 [0]) w) : readMem m 4 1 = some [0] := by
      cases h; assumption
    have bad := get (FutexDRF.Proofs.sc_step ans.2.1)
    simp [readMem, set] at bad

theorem alias_gap (p : RaceUB.Policy) :
    Checked .ra p aliasClient 0 2 start stale (AtomicWord.put start key 1) ∧
      ∀ u, ¬ Checked .sc .conflict aliasClient 0 2 start stale u :=
  ⟨ExtensionRace.base_to_checked stale_ra,
    fun _ h => stale_not_sc ((ExtensionRace.checked_iff_of_no_fault alias_safe).mp h)⟩

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Proofs
