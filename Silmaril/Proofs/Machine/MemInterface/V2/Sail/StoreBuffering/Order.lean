module

public import Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread next Move)
open Silmaril.Memory (shuffles)

private abbrev Code := While.Code x86Interface
private abbrev MoveCode := Move x86Interface Code

private def wr (b : Bool) : XEvent Thread := .store [b] (address b).toNat [1]
private def rd (b : Bool) : XEvent Thread := .load [b] (address (!b)).toNat [0]
private def test (b : Bool) : Code :=
  .ite (ByteWhile.guard (ByteWhile.x86 address) (.rel (· == ·) (.var (!b)) (.val 0))) .skip .skip

/-- Residual control indexed by the remaining instructions, conditional
on every returned byte being zero. -/
private inductive Pending (b : Bool) : Code → Word → Prop
  | start : Pending b (ByteWhile.parallel (ByteWhile.x86 address) (branch b)) [wr b, rd b]
  | written : Pending b (.seq (.atom (.ret (some ()))) (test b)) [rd b]
  | advance : Pending b (.seq .skip (test b)) [rd b]
  | read : Pending b (test b) [rd b]
  | choose (v : Bool) : Pending b (.ite (.ret (some v)) .skip .skip) []
  | stop : Pending b .skip []

private theorem nested {b p xs} (h : Pending b p xs) (a : Bool) (ts : Thread) :
    next p (a :: ts) = .blocked := by cases h <;> rfl

private def ZeroReads (e : XEvent Thread) : Prop := ∀ v ∈ loaded e, v = 0

private def Ready (b : Bool) (xs : Word) : MoveCode → Prop
  | .blocked => True
  | .silent p => Pending b p xs
  | .request c k => ∀ r e, Control.Observes [b] c r e → ZeroReads e →
      ∃ ys, xs = e :: ys ∧ Pending b (k r) ys

private theorem ready {b p xs} (h : Pending b p xs) : Ready b xs (next p []) := by
  cases h with
  | start =>
    intro r e obs _
    cases obs
    exact ⟨_, rfl, .written⟩
  | written => exact Pending.advance
  | advance => exact Pending.read
  | read =>
    intro r e obs zero
    cases obs with
    | load n req ok res =>
      have hz : res.bytes 0 = 0 := zero _ (by change _ ∈ [res.bytes 0]; simp)
      refine ⟨[], ?_, Pending.choose (res.bytes 0 == 0)⟩
      change [rd b] = [.load [b] (address (!b)).toNat [(res.bytes 0).toBitVec]]
      rw [hz]
      rfl
  | choose v => cases v <;> exact Pending.stop
  | stop => trivial

private theorem empty_of_done {b p xs} (h : Pending b p xs) (d : While.done p) : xs = [] := by
  cases h <;> first | rfl | contradiction

private inductive PairState : Code → Word → Word → Prop
  | par {p q xs ys} (l : Pending false p xs) (r : Pending true q ys) :
      PairState (.par p q) xs ys
  | joined : PairState .skip [] []

private inductive Consume (e : XEvent Thread) (p : Code) : Word → Word → Prop
  | left {xs ys} (h : PairState p xs ys) : Consume e p (e :: xs) ys
  | right {xs ys} (h : PairState p xs ys) : Consume e p xs (e :: ys)

private def PairReady (t : Thread) (xs ys : Word) : MoveCode → Prop
  | .blocked => True
  | .silent p => PairState p xs ys
  | .request c k => ∀ r e, Control.Observes t c r e → ZeroReads e → Consume e (k r) xs ys

private theorem ready_left {q xs ys} (r : Pending true q ys) {move : MoveCode}
    (l : Ready false xs move) : PairReady [false] xs ys (move.wrap (fun p => .par p q)) := by
  cases move with
  | blocked => trivial
  | silent p => exact PairState.par l r
  | request c k =>
    intro v e obs hz
    obtain ⟨_, rfl, h⟩ := l v e obs hz
    exact Consume.left (.par h r)

private theorem ready_right {p xs ys} (l : Pending false p xs) {move : MoveCode}
    (r : Ready true ys move) : PairReady [true] xs ys (move.wrap (fun q => .par p q)) := by
  cases move with
  | blocked => trivial
  | silent q => exact PairState.par l r
  | request c k =>
    intro v e obs hz
    obtain ⟨_, rfl, h⟩ := r v e obs hz
    exact Consume.right (.par l h)

private theorem pair_ready {p xs ys} (h : PairState p xs ys) (t : Thread) :
    PairReady t xs ys (next p t) := by
  cases h with
  | joined => trivial
  | @par p q xs ys l r =>
    cases t with
    | nil =>
      simp only [next, Bool.and_eq_true]
      split
      · rename_i d
        rw [empty_of_done l d.1, empty_of_done r d.2]
        exact PairState.joined
      · trivial
    | cons side ts =>
      cases ts with
      | nil =>
        cases side
        · exact ready_left r (ready l)
        · exact ready_right l (ready r)
      | cons a tail =>
        cases side <;> simp [next, nested l, nested r, Move.wrap, PairReady]

private theorem shuffle_left {a : XEvent Thread} {xs ys es : Word}
    (h : es ∈ shuffles xs ys) : a :: es ∈ shuffles (a :: xs) ys := by
  cases ys with
  | nil => cases xs <;> simpa [shuffles] using h
  | cons y ys =>
    rw [shuffles]
    exact List.mem_append_left _ (List.mem_map_of_mem h)

private theorem shuffle_right {a : XEvent Thread} {xs ys es : Word}
    (h : es ∈ shuffles xs ys) : a :: es ∈ shuffles xs (a :: ys) := by
  cases xs with
  | nil => simpa [shuffles] using h
  | cons x xs =>
    rw [shuffles]
    exact List.mem_append_right _ (List.mem_map_of_mem h)

private theorem order {p xs ys} (h : PairState p xs ys) (zs : List Observation.Tick)
    (run : (While.program x86Interface).schedule.MTr p zs .skip)
    (zero : ∀ e ∈ Visible.events zs, ZeroReads e) : Visible.events zs ∈ shuffles xs ys := by
  induction zs generalizing p xs ys with
  | nil =>
    cases run
    cases h
    simp [Visible.events, shuffles]
  | cons z zs ih =>
    obtain ⟨q, step, tail⟩ := Cslib.LTS.MTr.cons_iff.mp run
    cases z with
    | env =>
      change p = q at step
      subst q
      exact ih h tail zero
    | silent t =>
      have nextState := pair_ready h t
      change next p t = .silent q at step
      rw [step] at nextState
      exact ih nextState tail zero
    | effect t e =>
      obtain ⟨c, v, ⟨k, eq, rfl⟩, obs⟩ := step
      have nextState := pair_ready h t
      rw [eq] at nextState
      have first := zero e (List.mem_cons_self ..)
      have rest : ∀ e' ∈ Visible.events zs, ZeroReads e' := fun e' he =>
        zero e' (List.mem_cons_of_mem _ he)
      cases nextState v e obs first with
      | left hp => exact shuffle_left (ih hp tail rest)
      | right hp => exact shuffle_right (ih hp tail rest)

/-- Local program order follows from successful WHILE completion and the
returned bytes alone. In particular, no trace filter enforces the stores. -/
theorem programOrder {es : Word}
    (run : Visible.Runs (While.program x86Interface).schedule
      (ByteWhile.parallel (ByteWhile.x86 address) program) es .skip)
    (eq : es.flatMap loaded = [0, 0]) :
    es ∈ shuffles [.store [false] 0 [1], .load [false] 1 [0]]
                  [.store [true] 1 [1], .load [true] 0 [0]] := by
  obtain ⟨zs, run, rfl⟩ := run
  apply order (.par .start .start) zs run
  intro e he v hv
  have mem : v ∈ (Visible.events zs).flatMap loaded := List.mem_flatMap.mpr ⟨e, he, hv⟩
  simpa [eq] using mem
end Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering.Proofs
