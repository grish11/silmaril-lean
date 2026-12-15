module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.TailReads

public section

namespace Silmaril.Wasm.Wax.Full.Validate.TailReads

open Target
open Binary.MultiFnFrame.LocalReads

/-- Production verdict on a defined function with only parameter locals. `k` is a
    definition ordinal and `j` an absolute function index. Their type slots
    are looked up separately, even if the signatures coincide. Exact arity
    excludes surplus stack values that a terminal call could discard. -/
theorem code (m : Target.Module) (cd : Bool) (k caller callee : Nat)
    (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) (a b ps rs : List BValType)
    (decl : m.functions[k]? = some caller) (fn : m.funcTypes[j.toNat]? = some callee)
    (callerSig : (moduleCtx m cd).funcType? caller = some (a, b))
    (calleeSig : (moduleCtx m cd).funcType? callee = some (ps, rs))
    (inputs : a.all isNumVec) (want : ps.all isNumVec) (ret : b.all isNumVec)
    (arity : xs.length = ps.length) :
    checkCode m (moduleCtx m cd) ⟨[], tailBody xs j⟩ k =
      match xs.mapM (fun i => a[i.toNat]?) with
      | none => .error s!"function {m.importCount .func + k}: unknown local"
      | some got =>
        if rs ≠ b then .error s!"function {m.importCount .func + k}: return_call results do not match"
        else if got ≠ ps then .error s!"function {m.importCount .func + k}: type mismatch" else .ok () :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TailReads.code m cd k caller callee xs j a b ps rs
    decl fn callerSig calleeSig inputs want ret arity

/-- Reading parameters in the given order, with repetitions, determines
    the arity. With matching results the code passes and the framed bytes
    denote exactly those reads and the selected call in the Core grammar.
    The bound includes the expression's end, excluding code-entry framing. -/
theorem checked_frame (m : Target.Module) (cd : Bool) (k caller callee : Nat)
    (xs : List Wasm.LocalIdx) (j : Wasm.FuncIdx) (a b ps : List BValType)
    (decl : m.functions[k]? = some caller) (fn : m.funcTypes[j.toNat]? = some callee)
    (callerSig : (moduleCtx m cd).funcType? caller = some (a, b))
    (calleeSig : (moduleCtx m cd).funcType? callee = some (ps, b))
    (inputs : a.all isNumVec) (ret : b.all isNumVec)
    (args : xs.mapM (fun i => a[i.toNat]?) = some ps) (F : Silmaril.Wasm.Binary.Core.Forms) :
    checkCode m (moduleCtx m cd) ⟨[], tailBody xs j⟩ k = .ok () ∧
      Silmaril.Wasm.Binary.Core.Expr F (tailBytes xs j) (tailCore xs j) ∧
      (tailBytes xs j).length ≤ 6 * xs.length + 7 :=
  Proofs.Wasm.Wax.Full.Compile.Validate.TailReads.checked_frame m cd k caller callee xs j a b ps
    decl fn callerSig calleeSig inputs ret args F

end Silmaril.Wasm.Wax.Full.Validate.TailReads
