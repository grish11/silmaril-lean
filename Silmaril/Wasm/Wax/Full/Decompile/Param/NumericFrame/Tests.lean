module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Tests

private theorem self {F : Frame} {args : List Operand}
    (hp : (F.params F.result).map Wasm.NumType.int = args.map Operand.type)
    (h : ∀ a ∈ args, Value F.entry a) : Value F.entry (.call (fidx 0) (.int F.result) args) := by
  refine .call _ _ _ (d := sigDef (F.sig F.result)) rfl (funcOfDef_sig _) ?_ ?_ h
  · simp [toList_nums, Frame.sig, hp, Function.comp_def]
  · simp [toList_nums, Frame.sig]

/-- Even with no local or parameter slots, the grammar admits a nullary self-call. -/
public theorem zero (name : String) (t : Wasm.IntType) :
    let F : Frame := ⟨fun _ => [], t, []⟩
    let m := F.core name [.call (fidx 0)]
    RoundTrip.pipeline m = .ok m := by
  let F : Frame := ⟨fun _ => [], t, []⟩
  have hv := self (F := F) (args := []) rfl (by simp)
  have result := pipeline (F := F) name (Body.last hv rfl)
  exact result

/-- The last local stores an i64 parameter. Both calls take i32, i64, i32
in order. The inner result occupies the middle position of the outer call. -/
public theorem nested (name : String) :
    let F : Frame := ⟨fun t => if t == .i32 then [] else [.i32,.i64,.i32], .i64, [.i32,.i64]⟩
    let k : Nat → Wasm.LocalIdx := fun j => ⟨Convert.idx j⟩
    let m := F.core name [.localGet (k 1), .localSet (k 4),
      .localGet (k 0), .localGet (k 2), .localGet (k 4), .localGet (k 0), .call (fidx 0),
      .localGet (k 2), .call (fidx 0)]
    RoundTrip.pipeline m = .ok m := by
  let F : Frame := ⟨fun t => if t == .i32 then [] else [.i32,.i64,.i32], .i64, [.i32,.i64]⟩
  let k : Nat → Wasm.LocalIdx := fun j => ⟨Convert.idx j⟩
  let a := Operand.get (k 0) (.int .i32)
  let b := Operand.get (k 2) (.int .i32)
  let c := Operand.get (k 4) (.int .i64)
  have ha : Value F.entry a := .get _ _ rfl
  have hb : Value F.entry b := .get _ _ rfl
  have hc : Value F.entry c := .get _ _ rfl
  let d := Operand.call (fidx 0) (.int .i64) [b,c,a]
  have hd : Value F.entry d := self rfl (by simp [ha,hb,hc])
  have hv := self (F := F) (args := [a,d,b]) rfl (by simp [ha,hb,hd])
  have hx : Value F.entry (.get (k 1) (.int .i64)) := .get _ _ rfl
  have result := pipeline (F := F) name (Body.put (k 4) hx rfl (Body.last hv rfl))
  exact result

meta section

private def get (k : Nat) : Wasm.Instr := .localGet ⟨Convert.idx k⟩
private def put (k : Nat) : Wasm.Instr := .localSet ⟨Convert.idx k⟩
private def call : Wasm.Instr := .call (fidx 0)

private def mixed : Frame :=
  ⟨fun t => if t == .i32 then [.i64] else [.i32,.i64,.i32], .i64, [.i32,.i64]⟩

private def check (F : Frame) (name : String) (code : List Wasm.Instr) (slots : List Nat) : Option Bool := do
  let m := F.core name code
  let (xs, ws) ← readFunc m 0
  let ast ← (Convert.decompile m).toOption
  let text ← (Render.render ast).toOption
  let p ← (parseString text).toOption
  let q ← (parseBytes text.toUTF8).toOption
  let out ← (Pipeline.toOutput {} p).toOption
  let (core, _) ← (Bridge.toCoreModule out.payload).toOption
  let back ← (RoundTrip.pipeline m).toOption
  return writes xs == slots && ast == F.ast name ws && p == q &&
    (Bridge.validateCore? out.payload).isSome && Bridge.moduleEq core m && Bridge.moduleEq back m

#guard check ⟨fun _ => [], .i32, []⟩ "" [call] [] == some true
#guard check ⟨fun _ => [], .i64, [.i32, .i64]⟩ "λ" [call, put 1, get 1] [1] == some true
#guard check { mixed with result := .i32 } "one" [get 0, call] [] == some true
#guard check mixed "λ\"\n" [get 1, put 4, get 0, get 2, .intBinOp .i32 .sub, put 3,
  get 3, put 0, .intConst .i64 (-1), get 4, .intBinOp .i64 .rotr, put 4,
  get 0, get 2, get 4, get 0, call, get 3, call] [4,3,0,4] == some true

private def rejected (code : List Wasm.Instr) : Bool :=
  (readFunc (mixed.core "" code) 0).isNone

#guard rejected [get 5]
#guard rejected [get 1, put 5, get 1]
#guard rejected [get 1, put 3, get 1]
#guard rejected [get 1, get 0, get 2, call]
#guard rejected [get 0, get 1, call]
#guard rejected [get 0, get 1, get 2, .call (fidx 1)]
#guard rejected [get 0]

end
end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Frame.Tests
