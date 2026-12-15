module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallThms
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param NumericBody

theorem agrees (F : Frame) : F.Agrees F.entry :=
  ⟨by simp [Frame.entry, Frame.slots, Context.funcBody, Function.comp_def], rfl⟩

theorem lookup {F : Frame} {C} (h : F.Agrees C) (k : Nat) (u : Wasm.NumType) :
    C.locals[k]? = some ⟨.set, Ty.num u⟩ ↔ ∃ t, F.slots[k]? = some t ∧ u = .int t :=
  h.calls.lookup k u

theorem target {F : Frame} {C} (h : F.Agrees C) {j : Nat} {d ps rs}
    (hf : C.funcs[j]? = some d) (hs : funcOfDef? d = some (ps, rs)) :
    j = 0 ∧ ps.toList = (F.params F.result).map (fun t => Ty.num (.int t)) ∧
      rs.toList = [Ty.num (.int F.result)] := by
  obtain ⟨G, hg, hp, hr⟩ := h.calls.target hf hs
  have hj := (List.getElem?_eq_some_iff.mp hg).1
  simp only [List.length_singleton] at hj
  have : j = 0 := by omega
  subst j
  cases hg
  exact ⟨rfl, hp, hr⟩

theorem inputs {F : Frame} {C} (h : F.Agrees C) : IntegerInputs C := h.calls.inputs

theorem types (F : Frame) (name code) :
    defaultCheckers.types? {} (F.core name code).types = some F.context.types :=
  types_sigs [F.sig .i32, F.sig .i64]

theorem typeAt (F : Frame) (t : Wasm.IntType) :
    F.context.type? (tyIdx t) = some (sigDef (F.sig t)) := by
  cases t <;> rfl

theorem expanded (s : NumSig) : (sigDef s).expand? = some (.func (nums s.1) (nums [s.2])) := by
  have h := funcOfDef_sig s
  unfold funcOfDef? at h
  split at h
  · cases h; assumption
  · cases h

theorem locals (C : Context) (ls : List Wasm.IntType) :
    localsCheck? tyOkC C (ls.map (fun t => .num (.int t))) =
      some (ls.map fun t => ⟨.set, .num (.int t)⟩) := by
  induction ls with
  | nil => rfl
  | cons t ls ih =>
    have one : localCheck? tyOkC C (.num (.int t)) = some ⟨.set, .num (.int t)⟩ := by
      cases t <;> rfl
    simp only [List.map_cons, localsCheck?, one, ih, Option.bind_eq_bind, Option.bind_some]
    rfl

theorem moduleContext (F : Frame) (name code) :
    Stack.moduleContext? (F.core name code) = some F.context := by
  unfold Stack.moduleContext?
  simp only [types, Option.bind_eq_bind, Option.bind_some]
  cases F with | mk ps t ls => cases t <;> with_unfolding_all rfl

theorem funcStateAtSlot (F : Frame) {C : Context} (code)
    {j : Wasm.TypeIdx} (ht : C.type? j = some (sigDef (F.sig F.result))) :
    Stack.funcState? C ({ F.func code with type := j } : Wasm.Func) = some ⟨F.entryAt C, [], false⟩ := by
  have hd : C.type? ({ F.func code with type := j } : Wasm.Func).type = _ := ht
  have hl : localsCheck? tyOkC C ({ F.func code with type := j } : Wasm.Func).locals = _ := locals C F.locals
  simp only [Stack.funcState?, hd, Option.bind_eq_bind, Option.bind_some, expanded, hl,
    toList_nums, Frame.sig, List.map_map, List.map_cons, List.map_nil]
  rfl

theorem funcStateAt (F : Frame) {C : Context} (code)
    (ht : C.type? (tyIdx F.result) = some (sigDef (F.sig F.result))) :
    Stack.funcState? C (F.func code) = some ⟨F.entryAt C, [], false⟩ :=
  funcStateAtSlot F code ht

theorem funcState (F : Frame) (code) :
    Stack.funcState? F.context (F.func code) = some ⟨F.entry, [], false⟩ :=
  funcStateAt F code (typeAt F F.result)

theorem readFunc_iff (F : Frame) (name code xs ws) :
    readFunc (F.core name code) 0 = some (xs, ws) ↔
      Body F.entry (.int F.result) xs ws ∧ Fold.flattenList xs = code := by
  have hf : (F.core name code).funcs[0]? = some (F.func code) := rfl
  simp only [readFunc, hf, moduleContext, funcState, Option.bind_eq_bind, Option.bind_some]
  exact read_iff

theorem self_call {F : Frame} {C} (ag : F.Agrees C) {args : List Operand}
    (hp : (F.params F.result).map Wasm.NumType.int = args.map Operand.type)
    (h : ∀ a ∈ args, Value C a) : Value C (.call (fidx 0) (.int F.result) args) :=
  ag.calls.call (G := F) rfl hp h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
