module

import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Integration

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
open Vex

private def nodes : List Node := [⟨0,1,.set 3⟩,⟨1,1,.set 7⟩,⟨2,1,.ret⟩]
private def dst := nodes.map Node.vex
private def src :=
  let a := (Node.mk 0 1 (.set 3)).vex
  let b := (Node.mk 1 1 (.set 7)).vex
  [{ a with statements := a.statements ++ b.statements, next := b.next },
    b,(Node.mk 2 1 .ret).vex]

set_option maxRecDepth 8192

private theorem safe (l : Codec.Layout) : Normalize.Certified .withMemory l src.length src := by
  change Normalize.Compatible _ l src dst ∧ Normalize.Compatible _ l dst dst ∧
    Normalize.Compatible _ l dst dst ∧ True
  refine ⟨?_, fun _ _ _ => .inl rfl, fun _ _ _ => .inl rfl,trivial⟩
  intro pc g s
  by_cases hp : pc = 0
  · subst pc
    exact .inr ⟨1,{g with rax := 3, rip := 1},s,rfl,rfl⟩
  · left
    simp [Normalize.step, src, dst, nodes, Node.vex, Ne.symm hp]

private theorem composed (l : Codec.Layout) (p : Nat) (g : Guest) (s : Codec.State)
    (o : Exit Codec.Fault Codec.Regs) :
    (∃ n, observe regs (execute .withMemory src l n p g s) = o) ↔
    (∃ m, Codec.execute (nodes.map Node.codec) l m p (regs g) s = o) := by
  apply normalizedCodec (dst := dst) rfl (safe l) (.inl (forward.mpr ?_))
  exact ⟨nodes, by simp +decide,rfl,rfl⟩

#print axioms composed
end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
