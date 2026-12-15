module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Text
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
open Lower Target
open GuardedLoops.Slots (pair decls)

def Clean (ts : List TInstr) :=
  (preorderList ts).flatMap typeRefs = [] ∧ Lower.refFuncs (preorderList ts) = [] ∧ Resolve.refFuncs ts = []

private theorem clean {p c x ts} (h : TextArm c x p ts) : Clean ts := by
  induction h <;> simp_all [Clean, pair, around, tailText, stepCode, typeRefs,
    preorderList, Target.Instr.preorder, Lower.refFuncs, Resolve.refFuncs]

theorem refs {p c x ts} (h : TextArm c x p ts) : Clean (textCode x ts) := by
  have := clean h
  simp_all [Clean, textCode, around, typeRefs, preorderList, Target.Instr.preorder,
    Lower.refFuncs, Resolve.refFuncs]

private theorem noLocals (r : Nat) : (decls r).flatMap (valRef ·.2) = [] := by
  unfold decls
  generalize List.range r = ids
  induction ids <;> simp_all [valRef]

theorem noTypes {p c x ts} (h : TextArm c x p ts) :
    ((textModule p x ts).fields.flatMap fun f => fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs) = [] := by
  simp only [textModule, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    fieldInstrs, fieldInstrsRev, fieldInstrsLeaf, List.reverseAux_eq, List.reverse_reverse, (refs h).1,
    fieldTypeRefs, fieldTypeRefsRev, fieldTypeRefsLeaf, noLocals]
  cbv

theorem noSynth {p c x ts} (h : TextArm c x p ts) (f : String → String)
    (sigs : List (String × Silmaril.Wasm.Wax.Full.FuncType)) (d : Bool) :
    synthesizedFields f sigs (textModule p x ts).fields d = [] := by
  unfold synthesizedFields
  rw [noTypes h]
  simp only [textModule, List.flatMap_cons, List.flatMap_nil, List.append_nil, (refs h).2.1]
  cbv

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
