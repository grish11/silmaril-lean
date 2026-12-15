module

public import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Proofs

open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (word readWord w64)
open V2.X86 Silmaril.X86.MemoryModel.Tso

variable {T : Type}

theorem load_iff (t : T) (a : BitVec 64) (es tail : List (XEvent T)) (v : Val) :
    instr t (.load readAcc ()) (word (w := w64) a) es v tail ↔
      ∃ b : Byte, v = word (w := w8) b ∧ es = .load t a.toNat [b] :: tail := by
  constructor
  · rintro ⟨_, _, _, call, obs, rfl⟩
    cases call with
    | load _ _ _ r ha =>
      simp [readWord, word] at ha
      cases ha
      cases obs
      exact ⟨_, rfl, by simp [Bridge.readResultToBytes, Bridge.uInt8ToByte, u8ToBV]⟩
  · rintro ⟨b, rfl, rfl⟩
    let r : ReadResult 1 0 := ⟨fun _ => bvToU8 b, Fin.elim0⟩
    refine ⟨_, _, _, .load _ _ a r rfl, .load _ _ rfl r, ?_⟩
    simp [Bridge.readResultToBytes, r, bvToU8, Bridge.uInt8ToByte]

theorem store_iff (t : T) (a : BitVec 64) (b : Byte) (es tail : List (XEvent T)) (v : Val) :
    instr t (.store writeAcc ()) (.pair (word (w := w64) a) (word (w := w8) b)) es v tail ↔
      v = .unit ∧ es = .store t a.toNat [b] :: tail := by
  constructor
  · rintro ⟨_, _, _, call, obs, rfl⟩
    cases call with
    | store _ _ _ _ _ ha hb =>
      simp [readWord, word] at ha hb
      cases ha; cases hb; cases obs
      exact ⟨rfl, by simp [Bridge.dataToBytes, bvToU8, Bridge.uInt8ToByte]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨_, _, _, .store _ _ _ a b rfl rfl,
      .store _ _ rfl _ _, ?_⟩
    simp [Bridge.dataToBytes, bvToU8, Bridge.uInt8ToByte]

private theorem sb_replay (t : Bool) (es : List (XEvent Bool)) :
    replay (SB.start t) t es (SB.zeros t) ↔
      es = [.store t (SB.addr t).toNat [1], .load t (SB.addr (!t)).toNat [0]] := by
  constructor
  · intro h
    cases h with
    | let₁ s l =>
      cases s with
      | op arg st =>
        cases arg with
        | pair x y =>
          cases x; cases y
          obtain ⟨rfl, rfl⟩ := (store_iff t (SB.addr t) 1 ..).mp st
          cases l with
          | let₁ ld ret =>
            cases ld with
            | op arg rd =>
              cases arg
              obtain ⟨b, rfl, rfl⟩ := (load_iff t (SB.addr (!t)) ..).mp rd
              cases ret
              rfl
  · rintro rfl
    apply Tm.Eval.let₁ (.op (.pair .var .var)
      ((store_iff t (SB.addr t) 1 ..).mpr ⟨rfl, rfl⟩))
    exact .let₁ (.op .var ((load_iff t (SB.addr (!t)) ..).mpr ⟨0, rfl, rfl⟩)) .var

theorem sb_evaluates : evaluates SB.start SB.word SB.zeros := by
  intro t
  apply (sb_replay ..).mpr
  cases t <;> rfl

theorem sb_drained : Execution XWeakStep Litmus.xinitial SB.word (xembed SB.finalHeap) := by
  let s := enqueue Litmus.xinitial false 0 [1]
  let u := enqueue s true 1 [1]
  let mid : XState Bool := ⟨writeMem u.memory 0 [1], Function.update u.buffer false []⟩
  have first : XFlush u mid := .head u false 0 [1] [] rfl
  have second := XFlush.head mid true 1 [1] [] rfl
  have empty : Function.update mid.buffer true [] = fun _ => [] := by
    funext t
    cases t <;> rfl
  rw [empty] at second
  exact .cons ⟨_, s, .refl, .store .., .refl⟩ <|
    .cons ⟨s, s, .refl, .load _ _ _ _ rfl, .refl⟩ <|
    .cons ⟨s, u, .refl, .store .., .refl⟩ <|
    .cons ⟨u, u, .refl, .load _ _ _ _ rfl, (Relation.ReflTransGen.single first).tail second⟩ (.nil _)

private def part (t : Bool) (es : List (XEvent Bool)) :=
  es.filter fun e => decide (e.thread = t)

open Silmaril.Memory (shuffles)

private theorem shuffle (es : List (XEvent Bool)) :
    es ∈ shuffles (part false es) (part true es) := by
  induction es with
  | nil => simp [shuffles, part]
  | cons e es ih =>
    have hp (t : Bool) : part t (e :: es) =
        if e.thread = t then e :: part t es else part t es := by simp [part, List.filter_cons]
    rw [hp, hp]
    generalize part false es = xs, part true es = ys at *
    cases e.thread <;> cases xs <;> cases ys <;> simp_all [shuffles]
    exact ih.imp_right Or.inl

private theorem sc_store (t : Bool) (a : Nat) (bs : List Byte) (es : List (XEvent Bool))
    (m u : Mem) :
    Execution SCStep m (.store t a bs :: es) u ↔ Execution SCStep (writeMem m a bs) es u := by
  constructor
  · intro h; cases h with | cons head tail => cases head; exact tail
  · exact fun h => .cons (.store ..) h

private theorem sc_load (t : Bool) (a : Nat) (bs : List Byte) (es : List (XEvent Bool))
    (m u : Mem) :
    Execution SCStep m (.load t a bs :: es) u ↔
      readMem m a bs.length = some bs ∧ Execution SCStep m es u := by
  constructor
  · intro h; cases h with | cons head tail => cases head; exact ⟨by assumption, tail⟩
  · exact fun h => .cons (.load _ _ _ _ h.1) h.2

theorem sb_forbidden {es : List (XEvent Bool)} {u : Mem}
    (h : evaluates SB.start es SB.zeros ∧ Execution SCStep Litmus.zeroMem es u) : False := by
  have left : part false es = Litmus.sbLeft := (sb_replay ..).mp (h.1 false)
  have right : part true es = Litmus.sbRight := (sb_replay ..).mp (h.1 true)
  have merge := shuffle es
  rw [left, right] at merge
  simp only [Litmus.sbLeft, Litmus.sbRight, shuffles, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at merge
  have run := h.2
  rcases merge with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sc_store, sc_load, writeMem, entryByte, readMem, Litmus.zeroMem] at run

end Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Proofs
