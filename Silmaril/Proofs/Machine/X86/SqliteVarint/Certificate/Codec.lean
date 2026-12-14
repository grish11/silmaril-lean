module

public import Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.Packets

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.CodecIR

open Silmaril.X86.SqliteVarint.Certificate
open Silmaril.X86.SqliteVarint.Certificate.CodecIR
open Silmaril.Machine.Ghidra.Varint.Codec

variable (r : Rule)

private def shift (s : Scratch) : Scratch := ⟨s.regs, s.temps.map (move r)⟩

private theorem size (a : Varnode) : (node r a).size = a.size := by
  cases a <;> rfl

private theorem read (s : Scratch) (a : Varnode) :
    (shift r s).read (node r a) = s.read a := by
  cases a <;> try rfl
  case u i n =>
    simp only [Scratch.read, node, shift, lookup]
    cases s.temps.find? (·.1 == i) <;> rfl

private theorem write (s : Scratch) (d : Varnode) (v : Nat) :
    (shift r s).write (node r d) v = (s.write d v).map (shift r) := by
  cases d <;> try rfl
  case u i n =>
    simp only [Scratch.write, node, aligned]
    split <;> rfl

private theorem copy (l : Layout) (c : State) (ft : Nat) (d a : Varnode) (rest : List Op) (s : Scratch) :
    executeOps l ft (.binary .INT_OR d a a :: rest) s c =
      executeOps l ft (.unary .COPY d a :: rest) s c := by
  simp only [executeOps, Binary.widths, Unary.widths, beq_self_eq_true, Bool.and_true]
  cases s.read a <;> simp only [bind, Except.bind, Binary.eval, Unary.eval, Nat.or_self] <;> rfl

private theorem ops (l : Layout) (c : State) (ft : Nat) (xs : List Op) (s : Scratch) :
    executeOps l ft (xs.map (op r)) (shift r s) c = executeOps l ft xs s c := by
  induction xs generalizing s c with
  | nil => rfl
  | cons o xs ih =>
    cases o with
    | unary f d a =>
      simp only [List.map_cons, op]
      split
      · rename_i h
        have hf : f = .COPY := by simpa using (Bool.and_eq_true_iff.mp h).2
        subst f
        rw [copy]
        simp only [executeOps, size, read, write, bindMap, ih]
      · simp only [executeOps, size, read, write, bindMap, ih]
    | binary => simp only [List.map_cons, op, executeOps, size, read, write, bindMap, ih]
    | CBRANCH =>
      cases xs with
      | nil => simp only [List.map_cons, List.map_nil, op, executeOps, size, read]; rfl
      | cons => rfl
    | BRANCH => cases xs <;> rfl
    | LOAD_RAM => simp only [List.map_cons, op, executeOps, size, read, write, bindMap, ih]
    | STORE_RAM => simp only [List.map_cons, op, executeOps, size, read, ih]
    | RETURN => rfl

private theorem body (i : Instr) (l : Layout) (s : Regs) (c : State) (h : Op.RETURN .RIP ∉ i.ops) :
    i.step l s c = executeOps l (i.pc + i.size) i.ops ⟨s, []⟩ c := by
  unfold Instr.step
  split
  · rename_i he
    simp [he] at h
  · rfl

private theorem pc (i : Instr) : (edit r i).pc = i.pc := by
  unfold edit; split <;> rfl

private theorem step (i : Instr) (l : Layout) (s : Regs) (c : State) :
    (edit r i).step l s c = i.step l s c := by
  unfold edit
  split
  · rfl
  · rename_i h
    have hr : Op.RETURN .RIP ∉ i.ops := fun h' => h (.inr h')
    have hm : Op.RETURN .RIP ∉ i.ops.map (op r) := by
      intro hex
      obtain ⟨o, ho, he⟩ := List.mem_map.mp hex
      cases o <;> simp [op] at he
      · split at he <;> contradiction
      · subst_vars; contradiction
    rw [body _ _ _ _ hm, body _ _ _ _ hr]
    exact ops r l c _ _ ⟨s, []⟩

theorem execution {is js : List Instr} {rs : List Rule} (h : packets edit is js rs = true)
    (l : Layout) (fuel addr : Nat) (s : Regs) (c : State) :
    execute js l fuel addr s c = execute is l fuel addr s c := by
  induction fuel generalizing addr s c with
  | zero => rfl
  | succ fuel ih =>
    have hk := firstHit Instr.pc (fun i => i.step l s c) addr pc (fun r i => step r i l s c) h
    simp only [execute, ih]
    cases hj : js.find? (·.pc == addr) <;> cases hi : is.find? (·.pc == addr) <;>
      simp_all

end Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.CodecIR
