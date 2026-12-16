module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Defs
public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Ownership

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T : Type} {i a n : Nat} {m : Mem} {bs : List Byte} {e : XEvent T}

theorem missing (hole : m i = none) (hit : RA.InSpan a n i) : readMem m a n = none := by
  induction n generalizing a with
  | zero => unfold RA.InSpan at hit; omega
  | succ n ih =>
    by_cases h : i = a
    · subst a; simp [readMem, hole]
    · rw [readMem, ih (a := a + 1) (by unfold RA.InSpan at *; omega)]
      cases m a <;> rfl

theorem outside {k : Futex.Addr} {w : Futex.Word} (hole : m i = none)
    (read : Futex.readWord m k = some w) : ¬ RA.InSpan k.val 4 i := by
  intro hit
  rw [AtomicWord.read_iff, missing hole hit] at read
  contradiction

theorem store_miss (hole : m i = none) (miss : ¬ RA.InSpan a bs.length i) :
    writeMem m a bs i = none := by
  simp [writeMem, (RA.entry_none ..).mpr miss, hole]

theorem atomic_miss {u : Mem} {c : AtomicWord.Cmd} {w : Futex.Word}
    (upd : AtomicWord.Update m c w u) (hole : m i = none) :
    ¬ RA.InSpan c.addr.val 4 i ∧ u i = none := by
  have miss := outside hole upd.1
  rw [upd.2, AtomicWord.put_frame _ _ _ _ (by unfold RA.InSpan at miss; omega)]
  exact ⟨miss, hole⟩

variable [DecidableEq T]

theorem wait_miss {w v : Futex.Slots T} {f : Futex.Event T} (step : Futex.Step m w f v)
    (hole : m i = none) : ¬ needs i (.inr (.inr f)) := by
  cases f with
  | wait t k x r =>
    cases r with
    | pending => exact outside hole step.2.1
    | mismatch => exact outside hole step.2.1.choose_spec.1
  | wake | resume => exact id

structure Zero (i : Nat) (s : RA.State T) : Prop where
  stamp : s.latest i = 0
  data : RA.finalMem s i = none

theorem ra_plain {s u : RA.State T} (step : RA.Step s e u) (gap : Zero i s)
    (miss : ¬ supplies i (.inl e)) : ¬ needs i (.inl e) ∧ Zero i u := by
  cases e with
  | load t a bs =>
    obtain ⟨same, eq⟩ := RA.load_frame step
    refine ⟨fun hit => ?_, ⟨by rw [same, gap.stamp], by rw [eq, gap.data]⟩⟩
    obtain ⟨src, _, read, bound⟩ := RA.load_sources step
    have hx := (bound i hit).2.1
    have old : src i = s.latest i := by rw [gap.stamp] at hx ⊢; omega
    have hole : RA.atView s src i = none := by rw [RA.atView, old]; exact gap.data
    rw [missing hole hit] at read
    contradiction
  | store =>
    obtain ⟨s', u'⟩ := RA.store_frame step miss
    exact ⟨id, s'.trans gap.stamp, u'.trans gap.data⟩
  | fence =>
    obtain ⟨same, eq⟩ := RA.fence_frame step
    exact ⟨id, by rw [same, gap.stamp], by rw [eq, gap.data]⟩
  | rmw => cases step

/-- No thread may forward a byte that has never been issued. -/
structure Absent (i : Nat) (s : XState T) : Prop where
  data : s.memory i = none
  pending : ∀ t b, b ∈ s.buffer t → entryByte b.1 b.2 i = none

variable {s u : XState T}

theorem flush (step : XFlush s u) (h : Absent i s) : Absent i u := by
  cases step with
  | head t a bs rest eq =>
    have none := h.pending t (a, bs) (by simp [eq])
    refine ⟨by simp [writeMem, none, h.data], fun v b hv => h.pending v b ?_⟩
    by_cases same : v = t
    · subst v; simp only [Function.update_self] at hv; rw [eq]; exact .tail _ hv
    · simpa [Function.update_of_ne same] using hv

private theorem flushes (steps : XFlushes s u) (h : Absent i s) : Absent i u := by
  induction steps with
  | refl => exact h
  | tail _ step ih => exact flush step ih

private theorem buffer (xs : List (Nat × List Byte)) (h : ∀ b ∈ xs, entryByte b.1 b.2 i = none) :
    readBufByte i xs = none := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨a, bs⟩ := b
    simp [readBufByte, ih (fun v hv => h v (.tail _ hv)), h (a, bs) (.head _)]

theorem tso_plain {t : T} {c r} (ans : Control.tso t c r e s u) (h : Absent i s)
    (miss : ¬ supplies i (.inl e)) : ¬ needs i (.inl e) ∧ Absent i u := by
  let P : Control.Program x86Interface T Unit := ⟨fun _ _ _ => False, fun _ _ _ _ _ => True⟩
  obtain ⟨before, _, pre, step, post⟩ :=
    ((Control.tso_factors P ((), s) (.effect t e) ((), u)).mp ⟨c, r, trivial, ans⟩).2.2
  have gap := flushes pre h
  cases step with
  | load v a bs read =>
    refine ⟨fun hit => ?_, flushes post gap⟩
    have hole : viewMem before v i = none := by simp [viewMem, buffer _ (gap.pending v), gap.data]
    rw [readView, missing hole hit] at read
    contradiction
  | fence => exact ⟨id, flushes post gap⟩
  | rmw => cases ans.1
  | store v a bs =>
    refine ⟨id, flushes post ⟨gap.data, fun z b hb => ?_⟩⟩
    by_cases same : z = v
    · subst z
      simp only [enqueue, Function.update_self, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact gap.pending v b hb
      · exact (RA.entry_none ..).mpr miss
    · exact gap.pending z b (by simpa [enqueue, Function.update_of_ne same] using hb)

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Proofs
