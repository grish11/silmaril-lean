module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

open Silmaril.X86.MemoryModel.Tso RaceUB
open MixedScheduler (Ready)

private theorem store (m : Mem) (a : Nat) (b : Byte) (x : Nat) :
    writeMem m a [b] x = if x = a then some b else m x := by
  by_cases h : x = a
  · subst x; simp [writeMem, entryByte]
  · have miss : entryByte a [b] x = none :=
      (RA.entry_none ..).mpr (by unfold RA.InSpan; simp; omega)
    simp [writeMem, miss, h]

theorem memory (a : Nat) (first : Bool) :
    Execution Protocol.step (bytes a) (word a first) (result a) := by
  let t := a + 2
  have rd : Protocol.step (result a) (.mem (.load 0 a [1])) (result a) :=
    .load _ _ _ _ (by simp [readMem, result])
  have tail : Execution Protocol.step (result a)
      [.sync t .finish, .sync 0 (.join t), .mem (.load 0 a [1])] (result a) :=
    .cons rfl (.cons rfl (.cons rd (.nil _)))
  cases first
  · have eq : writeMem (writeMem (bytes a) (a + 1) [2]) a [1] = result a := by
      funext x
      by_cases h : x = a <;> by_cases k : x = a + 1 <;> simp [store, result, bytes, h, k]
    exact .cons rfl (.cons (SCStep.store _ _ _ _) (.cons (eq ▸ SCStep.store _ _ _ _) tail))
  · have eq : writeMem (writeMem (bytes a) a [1]) (a + 1) [2] = result a := by
      funext x
      by_cases h : x = a <;> by_cases k : x = a + 1 <;> simp [store, result, bytes, h, k]
    exact .cons rfl (.cons (SCStep.store _ _ _ _) (.cons (eq ▸ SCStep.store _ _ _ _) tail))

theorem ready (a : Nat) (first : Bool) (fits : a + 1 < 2 ^ 64) :
    ∃ y, Execution Ready (initial a).2 (word a first) y ∧ y.status (a + 2) = .joined := by
  have addr (x : Nat) (h : x < 2 ^ 64) : ∃ v : BitVec 64, v.toNat = x :=
    ⟨BitVec.ofNat 64 x, Nat.mod_eq_of_lt h⟩
  let t := a + 2
  have fresh : t ≠ 0 := by omega
  let init := MixedScheduler.parent
  let w := {init with status := Function.update init.status t .active}
  let x := {w with status := Function.update w.status t .finished}
  let y := {x with status := Function.update x.status t .joined}
  have spawn : Ready init (.sync 0 (.spawn t)) w := by
    simp [Ready, Protocol.next, init, MixedScheduler.parent, Protocol.initial, w, fresh]
  have hm : w.status 0 = .active := by simp [w, fresh.symm, init, MixedScheduler.parent, Protocol.initial]
  have hc : w.status t = .active := by simp [w]
  have c : Ready w (.mem (.store t a [1])) w := ⟨hc, addr a (by omega), rfl⟩
  have p : Ready w (.mem (.store 0 (a + 1) [2])) w := ⟨hm, addr _ fits, rfl⟩
  have finish : Ready w (.sync t .finish) x := by simp [Ready, Protocol.next, x, hc]
  have join : Ready x (.sync 0 (.join t)) y := by simp [Ready, Protocol.next, x, y, fresh.symm, hm]
  have live : y.status 0 = .active := by simp [y, x, fresh.symm, hm]
  have load : Ready y (.mem (.load 0 a [1])) y := ⟨live, addr a (by omega), rfl⟩
  have tail := Silmaril.Memory.Execution.cons finish (.cons join (.cons load (.nil _)))
  refine ⟨y, ?_, by change y.status t = _; simp [y]⟩
  cases first
  · exact .cons spawn (.cons p (.cons c tail))
  · exact .cons spawn (.cons c (.cons p tail))

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs
