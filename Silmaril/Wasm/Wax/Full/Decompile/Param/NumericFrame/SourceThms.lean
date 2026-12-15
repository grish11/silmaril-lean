module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Context
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Core
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Source

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame

open Wasm.Validation

variable {F : Frame} {C : Context} {xs : List Fold.Term} {ws : List (Instr Loc)}

theorem agrees (F : Frame) : F.Agrees F.entry :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.agrees F

/-- Parameters precede declared locals. Out-of-range indices have no witness. -/
theorem Agrees.lookup (h : F.Agrees C) (k : Nat) (u : Wasm.NumType) :
    C.locals[k]? = some ⟨.set, Ty.num u⟩ ↔ ∃ t, F.slots[k]? = some t ∧ u = .int t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.lookup h k u

theorem Agrees.target (h : F.Agrees C) {j : Nat} {d ps rs}
    (hf : C.funcs[j]? = some d) (hs : funcOfDef? d = some (ps, rs)) :
    j = 0 ∧ ps.toList = (F.params F.result).map (fun t => Ty.num (.int t)) ∧
      rs.toList = [Ty.num (.int F.result)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.target h hf hs

theorem Agrees.inputs (h : F.Agrees C) : IntegerInputs C :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.inputs h

/-- Recognition uses exactly the independent grammar in this frame. -/
theorem readFunc_iff (F : Frame) (name code xs ws) :
    readFunc (F.core name code) 0 = some (xs, ws) ↔
      Body F.entry (.int F.result) xs ws ∧ Fold.flattenList xs = code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.readFunc_iff F name code xs ws

theorem valid (name : String) (h : Body F.entry (.int F.result) xs ws) :
    ModuleValid (F.core name (Fold.flattenList xs)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.valid name h

/-- Both declared signatures survive, including the unused one. -/
theorem decompile (name : String) (h : Body F.entry (.int F.result) xs ws) :
    Convert.decompile (F.core name (Fold.flattenList xs)) = .ok (F.ast name ws) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.decompile name h

/-- The ordinary renderer and both parser entries recover the entire frame up to locations. -/
theorem parse (name : String) (h : Body F.entry (.int F.result) xs ws) :
    ∃ text p, Render.render (F.ast name ws) = .ok text ∧ parseString text = .ok p ∧
      parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = F.ast name ws :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.parse name h

/-- Construct a call from an ordered list of typed arguments, including the empty list. -/
theorem Agrees.self_call (ag : F.Agrees C) {args : List Operand}
    (hp : (F.params F.result).map Wasm.NumType.int = args.map Operand.type)
    (h : ∀ a ∈ args, Value C a) : Value C (.call (fidx 0) (.int F.result) args) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.self_call ag hp h

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame
