module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.AtomicWord.Word
import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms
import Silmaril.X86.MemoryModel.Tso.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Proofs

open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word)

variable {T : Type} {t u : T} {e f : Event T} {c : Cmd} {old : Word}

theorem sc_iff {m m' : Mem} :
    sc t c old e m m' ↔ e = ⟨t, c, old⟩ ∧ Update m c old m' := by
  constructor
  · rintro ⟨rfl, h⟩
    cases h with
    | rmw _ _ _ _ read _ => exact ⟨rfl, (read_iff ..).mpr read, rfl⟩
  · rintro ⟨rfl, data, rfl⟩
    exact ⟨rfl, .rmw _ _ _ _ _ ((read_iff ..).mp data) rfl⟩

variable [DecidableEq T]

theorem tso_iff {s s' : XState T} :
    tso t c old e s s' ↔ e = ⟨t, c, old⟩ ∧ s.buffer t = [] ∧
      Update s.memory c old s'.memory ∧ s'.buffer = s.buffer := by
  constructor
  · rintro ⟨rfl, h⟩
    obtain ⟨empty, data, _, rfl⟩ := rmw_atomic.mp h
    exact ⟨rfl, empty, ⟨(read_iff ..).mpr data, rfl⟩, rfl⟩
  · rintro ⟨rfl, empty, ⟨data, write⟩, buf⟩
    refine ⟨rfl, rmw_atomic.mpr ⟨empty, (read_iff ..).mp data, rfl, ?_⟩⟩
    cases s'
    cases write
    cases buf
    rfl

theorem tso_visible {s s' : XState T} (h : tso t c old e s s') :
    viewMem s' t = s'.memory := by
  obtain ⟨_, empty, _, buf⟩ := tso_iff.mp h
  funext x
  simp [viewMem, buf, empty, readBufByte]

variable {s s' s'' : RA.State T}

private theorem commit_mem {k : Nat} (fresh : s.history k = none)
    (later : ∀ x, RA.InSpan e.cmd.addr.val 4 x → s.latest x ≤ k) :
    RA.finalMem (commit s e k) = put (RA.finalMem s) e.cmd.addr e.cmd.desired := by
  funext x
  let bs := bytes e.cmd.desired
  have len : bs.length = 4 := rfl
  by_cases hx : RA.InSpan e.cmd.addr.val bs.length x
  · have le := later x (len ▸ hx)
    cases hb : entryByte e.cmd.addr.val bs x with
    | none => exact ((RA.entry_none ..).mp hb hx).elim
    | some b =>
      simp [RA.finalMem, RA.atView, commit, RA.advance, ← show bs = bytes _ from rfl,
        ite_eq_left hx, le, put, writeMem, hb]
  · have hb := (RA.entry_none ..).mpr hx
    by_cases eq : s.latest x = k <;>
      simp [RA.finalMem, RA.atView, commit, RA.advance, ← show bs = bytes _ from rfl,
        hx, eq, fresh, put, writeMem, hb]

theorem ra_update (h : ra t c old e s s') :
    Update (RA.finalMem s) c old (RA.finalMem s') := by
  obtain ⟨rfl, data, ready, finish⟩ := h
  refine ⟨data, ?_⟩
  by_cases ok : c.succeeds old = true
  · rw [ite_eq_left ok] at finish
    obtain ⟨k, fresh, later, rfl⟩ := finish
    simp only [Cmd.next, ok, ↓reduceIte]
    apply commit_mem fresh
    intro x hx
    exact (ready x hx).1.le.trans later.le
  · rw [ite_eq_right ok] at finish
    subst s'
    simp only [Cmd.next, ite_eq_right ok, put_back data]
    rfl

theorem ra_mismatch (h : ra t c old e s s') (failed : c.succeeds old = false) :
    s'.history = s.history ∧ s'.latest = s.latest ∧
      ∀ x, ¬ RA.InSpan c.addr.val 4 x → s'.view t x = s.view t x := by
  obtain ⟨rfl, _, _, finish⟩ := h
  simp [failed] at finish
  subst s'
  exact ⟨rfl, rfl, fun x hx => by simp [miss, RA.advance, bytes, hx]⟩

theorem ra_acquire (h : ra t c old e s s') (acq : c.acquires old = true) (x : Nat) :
    prior s c.addr x ≤ s'.view t x := by
  obtain ⟨rfl, _, _, finish⟩ := h
  simp [Cmd.acquires] at acq
  rw [ite_eq_left acq.1] at finish
  obtain ⟨k, _, _, rfl⟩ := finish
  simp only [commit, Function.update_self, acq.2, Bool.false_eq_true, ↓reduceIte]
  exact (Nat.le_max_right ..).trans (RA.advance_mono (RA.join (s.view t) (prior s c.addr)) _ _ _ x)

private theorem prior_commit (s : RA.State T) (e : Event T) (k : Nat)
    (later : s.latest e.cmd.addr.val < k) :
    prior (commit s e k) e.cmd.addr = RA.advance
      (if e.cmd.releases then RA.join (s.view e.thread) (prior s e.cmd.addr)
       else prior s e.cmd.addr) e.cmd.addr.val (bytes e.cmd.desired) k := by
  have hx : RA.InSpan e.cmd.addr.val (bytes e.cmd.desired).length e.cmd.addr.val := by
    simp [RA.InSpan, bytes]
  simp [prior, commit, RA.released, RA.advance, ite_eq_left hx, later.le]

theorem ra_release (h : ra t c old e s s') (rel : c.op = .exchangeRelease) (x : Nat) :
    s.view t x ≤ prior s' c.addr x := by
  obtain ⟨rfl, _, _, finish⟩ := h
  have ok : c.succeeds old = true := by simp [Cmd.succeeds, rel]
  rw [ite_eq_left ok] at finish
  obtain ⟨k, _, later, rfl⟩ := finish
  rw [prior_commit s ⟨t, c, old⟩ k later]
  simp only [Cmd.releases, rel, beq_self_eq_true, ↓reduceIte]
  exact (Nat.le_max_left ..).trans (RA.advance_mono (RA.join (s.view t) (prior s c.addr)) _ _ _ x)

theorem ra_carries (h : ra t c old e s s') (x : Nat) :
    prior s c.addr x ≤ prior s' c.addr x := by
  obtain ⟨rfl, _, _, finish⟩ := h
  split at finish
  · obtain ⟨k, _, later, rfl⟩ := finish
    rw [prior_commit s ⟨t, c, old⟩ k later]
    split
    · exact (Nat.le_max_right ..).trans (RA.advance_mono (RA.join (s.view t) (prior s c.addr)) _ _ _ x)
    · exact RA.advance_mono ..
  · subst s'
    exact le_rfl

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Proofs
