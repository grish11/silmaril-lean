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

private def a : Graph.Node := { origin := 0, addr := 0, size := 2, ins := [0,1] }
private def b : Graph.Node := { origin := 1, addr := 1, size := 1, ins := [1] }
private def c : Graph.Node := { origin := 2, addr := 2, size := 1, ins := [2] }
private def cut := Graph.fresh a 1 0 [0]
private def input : Graph.CFG := { nodes := [a,b,c] }
private def output : Graph.CFG :=
  { nodes := [b,c,cut], edges := [((cut,b),Graph.boring cut)],
    replacements := [(a,cut)], normalized := true }

private theorem changed : src ≠ dst := by
  intro h
  have sizes := congrArg (fun bs => bs.map (fun b => b.statements.length)) h
  contradiction

#print axioms changed

private theorem graphAccepted : Graph.Projection.certify 0 1 input src = some (output,dst) := rfl

private theorem composed (l : Codec.Layout) (p : Nat) (g : Guest) (s : Codec.State)
    (o : Exit Codec.Fault Codec.Regs) :
    (∃ n, observe regs (execute .withMemory src l n p g s) = o) ↔
    (∃ m, Codec.execute (nodes.map Node.codec) l m p (regs g) s = o) := by
  apply graphCodec graphAccepted (.inl (forward.mpr ?_))
  exact ⟨nodes, by simp +decide,rfl,rfl⟩

private def unsynced (ys : List Raw.Stmt) : Bool :=
  let xs := Normalize.setBody 0 3
  Normalize.setSplitOK (Normalize.boring 0 [] (xs ++ ys) 2)
    (Normalize.boring 0 [] xs 1) (Normalize.boring 1 [] ys 2)

example : unsynced [.mark 1 1 0, .put offRAX (.get offRIP 64)] = false := rfl
example : unsynced (Normalize.setBody 1 (bitMod 64)) = false := rfl

#print axioms graphAccepted
#print axioms composed
end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
