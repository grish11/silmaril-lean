module

public import Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.StoreBuffering.Order

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread)

open Silmaril.Memory (shuffles)

private theorem stores {m u : Mem} {t : Thread} {a : Nat} {bs : List Byte} {es : Word}
    (h : Execution SCStep m (.store t a bs :: es) u) : Execution SCStep (writeMem m a bs) es u := by
  cases h with | cons hs tail => cases hs; exact tail

private theorem loads {m u : Mem} {t : Thread} {a : Nat} {bs : List Byte} {es : Word}
    (h : Execution SCStep m (.load t a bs :: es) u) :
    readMem m a bs.length = some bs ∧ Execution SCStep m es u := by
  cases h with
  | cons hs tail => cases hs with | load _ _ _ hr => exact ⟨hr, tail⟩

private theorem impossible {es : Word} {m : Mem}
    (hs : es ∈ shuffles [.store [false] 0 [1], .load [false] 1 [0]]
                        [.store [true] 1 [1], .load [true] 0 [0]])
    (hm : Execution SCStep Litmus.zeroMem es m) : False := by
  simp only [shuffles, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | have := (loads (stores (stores hm))).1
      contradiction
    | have := (loads (stores (loads (stores hm)).2)).1
      contradiction

/-- No completing SC execution of the source program can return two zeros. -/
theorem sc_forbidden : [0, 0] ∉ scOutcomes program := by
  intro h
  obtain ⟨es, m, run, _, eq⟩ := (Observation.mem_instructions ..).mp h
  obtain ⟨hc, hm⟩ := (Visible.sc_iff ..).mp run
  exact impossible (programOrder hc eq) hm

private def es : Word :=
  [.store [false] 0 [1], .store [true] 1 [1], .load [false] 1 [0], .load [true] 0 [0]]

private def ticks : List Observation.Tick :=
  [.effect [false] (.store [false] 0 [1]), .effect [true] (.store [true] 1 [1]),
   .silent [false], .silent [false], .effect [false] (.load [false] 1 [0]), .silent [false],
   .silent [true], .silent [true], .effect [true] (.load [true] 0 [0]), .silent [true],
   .silent []]

private def zero : ReadResult 1 0 := ⟨fun _ => 0, Fin.elim0⟩

private theorem controlRun : Visible.Runs (While.program x86Interface).schedule
    (ByteWhile.parallel (ByteWhile.x86 address) program) es .skip := by
  refine ⟨ticks, ?_, rfl⟩
  refine .stepL ⟨_, _, ⟨_, rfl, rfl⟩, .store 1 ⟨writeAcc, 0, ()⟩ rfl (fun _ => 1) Fin.elim0⟩ ?_
  refine .stepL ⟨_, _, ⟨_, rfl, rfl⟩, .store 1 ⟨writeAcc, 1, ()⟩ rfl (fun _ => 1) Fin.elim0⟩ ?_
  refine .stepL rfl (.stepL rfl ?_)
  refine .stepL ⟨_, _, ⟨_, rfl, rfl⟩, .load 1 ⟨readAcc, 1, ()⟩ rfl zero⟩ (.stepL rfl ?_)
  refine .stepL rfl (.stepL rfl ?_)
  exact .stepL ⟨_, _, ⟨_, rfl, rfl⟩, .load 1 ⟨readAcc, 0, ()⟩ rfl zero⟩
    (.stepL rfl (.stepL rfl .refl))

private def pending : XState Thread :=
  enqueue (enqueue (xembed Litmus.zeroMem) [false] 0 [1]) [true] 1 [1]

private theorem buffered : Execution XWeakStep (xembed Litmus.zeroMem) es pending :=
  .cons ⟨_, _, .refl, .store .., .refl⟩
    (.cons ⟨_, _, .refl, .store .., .refl⟩
      (.cons ⟨_, _, .refl, .load _ _ _ _ rfl, .refl⟩
        (.cons ⟨_, _, .refl, .load _ _ _ _ rfl, .refl⟩ (.nil _))))

private def first : XState Thread :=
  ⟨writeMem pending.memory 0 [1], Function.update pending.buffer [false] []⟩

private def last : XState Thread :=
  ⟨writeMem first.memory 1 [1], Function.update first.buffer [true] []⟩

private theorem flushes : XFlushes pending last :=
  (Relation.ReflTransGen.single (XFlush.head pending [false] 0 [1] [] rfl)).tail
    (XFlush.head first [true] 1 [1] [] rfl)

private theorem drained (t : Thread) : last.buffer t = [] := by
  by_cases h : t = [true]
  · subst t; rfl
  by_cases h' : t = [false]
  · subst t; rfl
  simp [last, first, pending, enqueue, xembed, Function.update_of_ne, h, h']

/-- With zeroed memory and empty initial FIFOs, both reads can see zero
and both stores can subsequently propagate before the final observation. -/
theorem tso_allowed : [0, 0] ∈ tsoOutcomes program := by
  apply (Observation.mem_instructions ..).mpr
  refine ⟨es, last, ?_, drained, rfl⟩
  exact (Visible.tso_iff ..).mpr ⟨controlRun, pending, buffered, flushes⟩

/-- With the same byte projection, every complete SC outcome is also a
complete, drained TSO outcome. This direction is independent of the litmus. -/
theorem sc_subset_tso (p : Silmaril.Semantics.While.PProgram Bool UInt8 X86FenceKind) :
    scOutcomes p ⊆ tsoOutcomes p := by
  intro bytes h
  obtain ⟨es, m, run, _, eq⟩ := (Observation.mem_instructions ..).mp h
  exact (Observation.mem_instructions ..).mpr
    ⟨es, xembed m, Visible.of_sc run, fun _ => rfl, eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering.Proofs
