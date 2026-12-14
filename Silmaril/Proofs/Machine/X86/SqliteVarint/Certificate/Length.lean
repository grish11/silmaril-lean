module

public import Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.Packets

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.Length

open Silmaril.X86.SqliteVarint.Certificate
open Silmaril.X86.SqliteVarint.Certificate.Length
open Silmaril.Machine.Ghidra.Varint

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

private theorem bindShift {α : Type} (e : Except Fault Scratch) (k : Scratch → Except Fault α) :
    (e.map (shift r) >>= k) = (e >>= fun s => k (shift r s)) := by
  cases e <;> rfl

private theorem copy (ft : Nat) (d a : Varnode) (rest : List Op) (s : Scratch) :
    executeOps ft (.binary .INT_OR d a a :: rest) s =
      executeOps ft (.unary .COPY d a :: rest) s := by
  simp only [executeOps, Binary.widths, Unary.widths, beq_self_eq_true, Bool.and_true]
  cases s.read a <;> simp only [bind, Except.bind, Binary.eval, Unary.eval, Nat.or_self] <;> rfl

private theorem ops (ft : Nat) (xs : List Op) (s : Scratch) :
    executeOps ft (xs.map (op r)) (shift r s) = executeOps ft xs s := by
  induction xs generalizing s with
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
        simp only [executeOps, size, read, write, bindShift, ih]
      · simp only [executeOps, size, read, write, bindShift, ih]
    | binary => simp only [List.map_cons, op, executeOps, size, read, write, bindShift, ih]
    | CBRANCH =>
      cases xs with
      | nil => simp only [List.map_cons, List.map_nil, op, executeOps, size, read]; rfl
      | cons => rfl
    | LOAD_RAM | RETURN => rfl

private theorem body (i : Instr) (s : Regs) (h : Op.RETURN .RIP ∉ i.ops) :
    i.step s = executeOps (i.pc + i.size) i.ops ⟨s, []⟩ := by
  unfold Instr.step
  split
  · rename_i he
    simp [he] at h
  · rfl

private theorem pc (i : Instr) : (edit r i).pc = i.pc := by
  unfold edit; split <;> rfl

private theorem step (i : Instr) (s : Regs) : (edit r i).step s = i.step s := by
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
    rw [body _ _ hm, body _ _ hr]
    exact ops r _ _ ⟨s, []⟩

theorem execution {is js : List Instr} {rs : List Rule} (h : packets edit is js rs = true)
    (fuel addr : Nat) (s : Regs) : execute js fuel addr s = execute is fuel addr s := by
  induction fuel generalizing addr s with
  | zero => rfl
  | succ fuel ih =>
    have hk := firstHit Instr.pc (fun i => i.step s) addr pc (fun r i => step r i s) h
    simp only [execute, ih]
    cases hj : js.find? (·.pc == addr) <;> cases hi : is.find? (·.pc == addr) <;>
      simp_all

end Silmaril.Proofs.Machine.X86.SqliteVarint.Certificate.Length
