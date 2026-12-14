module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeReads.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeReads

public section

namespace Silmaril.Wasm.Wax.Full.Lower.BecomeReads

open Elab Binary.MultiFnFrame.LocalReads

/-- Production elaboration, lowering and index resolution for one prepared `become`.
    Any list of initialized i32/i64 reads is allowed, including repetitions.
    The tail call leaves no cells on the node and marks the continuation unreachable. -/
theorem expression (p : Site) (ret : Option Cell) (fr : List (String × String × Bool))
    (m : ModuleEnv) (s : State) (L : Lower.GC.LEnv) (info : TypeInfo) (u : Lower.LState)
    (e : Resolve.Env) (us : Resolve.TypeUses) (j : Silmaril.Wasm.FuncIdx)
    (prep : p.prepared ret m s) (names : p.names info u e j) :
    p.Compiles ret fr m s L info u e us j :=
  Proofs.Wasm.Wax.Full.Compile.Lower.BecomeReads.expression p ret fr m s L info u e us j prep names

/-- The resolved expression passes production validation as a parameter-only entry at
    definition ordinal `k`. The absolute target `j` selects its own type slot, even if
    the caller has an equal signature. The byte bound includes the end opcode and
    excludes code-entry framing. The target module and both name spaces are supplied. -/
theorem checked (p : Site) (ret : Option Cell) (fr : List (String × String × Bool))
    (m : ModuleEnv) (s : State) (L : Lower.GC.LEnv) (info : TypeInfo) (u : Lower.LState)
    (e : Resolve.Env) (us : Resolve.TypeUses) (j : Silmaril.Wasm.FuncIdx)
    (prep : p.prepared ret m s) (names : p.names info u e j)
    (out : Target.Module) (cd : Bool) (k caller callee : Nat) (a : List Target.BValType)
    (decl : out.functions[k]? = some caller) (fn : out.funcTypes[j.toNat]? = some callee)
    (callerSig : (Validate.moduleCtx out cd).funcType? caller =
      some (a, ret.toList.map fun _ => .i32))
    (calleeSig : (Validate.moduleCtx out cd).funcType? callee =
      some (p.reads.map Read.binaryType, ret.toList.map fun _ => .i32))
    (inputs : a.all Validate.isNumVec)
    (args : ∀ r ∈ p.reads, a[r.idx.toNat]? = some r.binaryType)
    (F : Silmaril.Wasm.Binary.Core.Forms) :
    let xs := p.reads.map Read.idx
    p.Compiles ret fr m s L info u e us j ∧
      Validate.checkCode out (Validate.moduleCtx out cd) ⟨[], tailBody xs j⟩ k = .ok () ∧
      Binary.Decode.Emits (Binary.expr (tailBody xs j)) (tailBytes xs j) ∧
      Silmaril.Wasm.Binary.Core.Expr F (tailBytes xs j) (tailCore xs j) ∧
      Binary.Decode.exprOf ⟨(tailBytes xs j).toArray⟩ = .ok (tailBody xs j) ∧
      (tailBytes xs j).length ≤ 6 * p.reads.length + 7 :=
  Proofs.Wasm.Wax.Full.Compile.Lower.BecomeReads.checked p ret fr m s L info u e us j prep names
    out cd k caller callee a decl fn callerSig calleeSig inputs args F

end Silmaril.Wasm.Wax.Full.Lower.BecomeReads
