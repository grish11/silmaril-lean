module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.ProjectionThms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.IndependentThms

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
open Vex

private theorem mapped {X Y} {f g : Nat → X} (zero : f 0 = g 0)
    (eq : ∀ y, y ≠ f 0 → ((∃ n, f n = y) ↔ ∃ m, g m = y))
    (obs : X → Y) (o : Y) :
    (∃ n, obs (f n) = o) ↔ ∃ m, obs (g m) = o := by
  have allResults (y : X) : (∃ n, f n = y) ↔ ∃ m, g m = y := by
    by_cases h : y = f 0
    · exact ⟨fun _ => ⟨0,zero.symm.trans h.symm⟩,fun _ => ⟨0,h.symm⟩⟩
    · exact eq y h
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨m,hm⟩ := (allResults _).mp ⟨n,rfl⟩
    exact ⟨m,by rw [hm,hn]⟩
  · rintro ⟨m,hm⟩
    obtain ⟨n,hn⟩ := (allResults _).mpr ⟨m,rfl⟩
    exact ⟨n,by rw [hn,hm]⟩

theorem normalized {src dst l B R a b is O p g r} (ok : Normalize.normalize src = some dst)
    (safe : Normalize.Certified .withMemory l src.length src)
    (bridge : Blocks B R a b dst is l) (hp : B p) (hr : R g r)
    (left : Exit Fault Guest → O) (right : Exit Codec.Fault Codec.Regs → O)
    (agree : ∀ y z, Result R y z → left y = right z) (s : Codec.State) (o : O) :
    (∃ n, left (execute .withMemory src l n p g s) = o) ↔
    (∃ m, right (Codec.execute is l m p r s) = o) := by
  refine Iff.trans ?_ (executionSets bridge hp hr left right agree s o)
  exact mapped (f := fun n => execute .withMemory src l n p g s)
    (g := fun n => execute .withMemory dst l n p g s) rfl
    (Normalize.result_iff ok safe p g s) left o

theorem normalizedCodec {src dst l is} (ok : Normalize.normalize src = some dst)
    (safe : Normalize.Certified .withMemory l src.length src)
    (tr : toCodec dst = some is ∨ toVex is = some dst)
    (p : Nat) (g : Guest) (s : Codec.State) (o : Exit Codec.Fault Codec.Regs) :
    (∃ n, observe regs (execute .withMemory src l n p g s) = o) ↔
    (∃ m, Codec.execute is l m p (regs g) s = o) := by
  apply normalized ok safe (acceptedBlocks tr) trivial rfl (observe regs) id
  rintro (e | ⟨v,u⟩) (d | ⟨t,w⟩) rel <;> simp_all [Result, observe]

theorem independentCalls {src dst l ps qs} (ok : NormalizeCalls.normalize src = some dst)
    (safe : NormalizeCalls.Certified l src.length src)
    (before : src.mapM Calls.decodeRaw = some ps)
    (after : dst.mapM Calls.decodeRaw = some qs)
    (s : Calls.Machine) (o : Except Calls.Error Calls.Machine) :
    (∃ n, Calls.Independent.execute l ps n s = o) ↔
    (∃ m, Calls.Independent.execute l qs m s = o) := by
  rw [Calls.Independent.execute_decoded l src ps before,
      Calls.Independent.execute_decoded l dst qs after]
  by_cases done : s.expected.isEmpty
  · have halt (bs : List Calls.Block) (n : Nat) : Calls.execute l bs n s = .ok s := by
      cases n <;> simp [Calls.execute, Calls.run, done]
    simp only [halt]
  have zero : Calls.execute l src 0 s = .error (.vex .exhausted) := by
    simp [Calls.execute, Calls.run, done]
  exact mapped (f := fun n => Calls.execute l src n s)
    (g := fun n => Calls.execute l dst n s) rfl (by rw [zero]; exact NormalizeCalls.result_iff ok safe s) id o

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
