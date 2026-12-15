module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Text
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Post
import all Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Post

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Lower Target
open GuardedLoops.Slots (pair decls)

private theorem clean {ns p c x ts} (h : Printed ns c x p ts) : Clean ts := by
  induction h <;> simp_all [Clean, scopedLoop, pair, around, tailText, stepCode, typeRefs,
    preorderList, Target.Instr.preorder, Lower.refFuncs, Resolve.refFuncs]

theorem refs {w : Root} {nm p c x ts} (h : Printed (w.names nm) c x p ts) : Clean (printedCode nm x ts w) := by
  have := clean h
  cases w <;> simp_all [Clean, printedCode, scopedLoop, around, typeRefs, preorderList, Target.Instr.preorder,
    Lower.refFuncs, Resolve.refFuncs]

theorem noTypes {w : Root} {nm p c x ts} (h : Printed (w.names nm) c x p ts) :
    ((printedModule p nm x ts w).fields.flatMap fun f => fieldTypeRefs f ++ (fieldInstrs f).flatMap typeRefs) = [] := by
  simp only [printedModule, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    fieldInstrs, fieldInstrsRev, fieldInstrsLeaf, List.reverseAux_eq, List.reverse_reverse, (refs h).1,
    fieldTypeRefs, fieldTypeRefsRev, fieldTypeRefsLeaf, noLocals]
  cbv

theorem noSynth {w : Root} {nm p c x ts} (h : Printed (w.names nm) c x p ts) (f : String → String)
    (sigs : List (String × Silmaril.Wasm.Wax.Full.FuncType)) (d : Bool) :
    synthesizedFields f sigs (printedModule p nm x ts w).fields d = [] := by
  unfold synthesizedFields
  rw [noTypes h]
  simp only [printedModule, List.flatMap_cons, List.flatMap_nil, List.append_nil, (refs h).2.1]
  cbv

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
