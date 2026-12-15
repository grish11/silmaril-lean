module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBinary.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBinary.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Tests

-- A closed recognition and compile-back instance at either width. Construct
-- the grammar witness from the entry signature without evaluating the compiler.
public theorem nested_roundTrip (name : String) (t : Wasm.IntType) :
    let k : Wasm.LocalIdx := ⟨Convert.idx 2⟩
    let j : Wasm.LocalIdx := ⟨Convert.idx 0⟩
    let m := binaryModule name t 1
      [.localGet j, .localSet k, .localGet k, .localGet j, .call (fidx 0),
       .localGet j, .call (fidx 0)]
    RoundTrip.pipeline m = .ok m := by
  let k : Wasm.LocalIdx := ⟨Convert.idx 2⟩
  let j : Wasm.LocalIdx := ⟨Convert.idx 0⟩
  let code : List Wasm.Instr :=
    [.localGet j, .localSet k, .localGet k, .localGet j, .call (fidx 0), .localGet j, .call (fidx 0)]
  obtain ⟨C, d, ps, rs, _, locals, funcs, sig, hp, hr, read⟩ := binary_read_iff name t 1 code
  let a := Operand.get j (.int t)
  let b := Operand.get k (.int t)
  have ha : Value C a := .get _ _ (by rw [locals]; rfl)
  have hb : Value C b := .get _ _ (by rw [locals]; rfl)
  have call (x : Operand) (hx : Value C x) (ht : x.type = .int t) :
      Value C (.call (fidx 0) (.int t) [x, a]) :=
    .call _ _ _ (by rw [funcs]; rfl) sig (by simp [hp, ht, a, Operand.get]) hr
      (by simpa using And.intro hx ha)
  have value := call _ (call b hb rfl) rfl
  have body := Body.put k ha (by rw [locals]; rfl) (Body.last value rfl)
  exact binary_pipeline (by decide) ((read _ _).mpr ⟨body, rfl⟩)

meta section

private def get (k : Nat) : Wasm.Instr := .localGet ⟨Convert.idx k⟩
private def put (k : Nat) : Wasm.Instr := .localSet ⟨Convert.idx k⟩
private def selfCall : Wasm.Instr := .call (fidx 0)

-- Use the last declared slot, overwrite a parameter, then write the same
-- local again. Preserve the distinct left and right arguments of each call.
private def nested (t : Wasm.IntType) : List Wasm.Instr :=
  [get 0, get 1, .intBinOp t .sub, put 3,
   get 3, get 1, selfCall, put 0,
   .intConst t (BitVec.ofInt t.width (-1)), get 0, .intBinOp t .rotl, put 3,
   get 2, get 3, selfCall, get 0, get 1, selfCall, selfCall]

private def check (name : String) (t : Wasm.IntType) (nl : Nat) (code : List Wasm.Instr)
    (slots : List Nat) : Option Bool := do
  let m := binaryModule name t nl code
  let (xs, ws) ← readFunc m 0
  let ast ← (Convert.decompile m).toOption
  let text ← (Render.render ast).toOption
  let p ← (parseString text).toOption
  let q ← (parseBytes text.toUTF8).toOption
  let out ← (Pipeline.toOutput {} p).toOption
  let (core, _) ← (Bridge.toCoreModule out.payload).toOption
  let back ← (RoundTrip.pipeline m).toOption
  return writes xs == slots && ast == binaryAst name t nl ws && p == q &&
    (Bridge.validateCore? out.payload).isSome && Bridge.moduleEq core m && Bridge.moduleEq back m

#guard check "λ" .i32 2 (nested .i32) [3, 0, 3] == some true
#guard check "" .i64 2 (nested .i64) [3, 0, 3] == some true
#guard check "run" .i64 0 [get 1] [] == some true

private def rejected (code : List Wasm.Instr) : Bool :=
  (readFunc (binaryModule "run" .i32 1 code) 0).isNone

#guard rejected [get 3]
#guard rejected [get 0, put 3, get 1]
#guard rejected [get 0, get 1, .call (fidx 1)]
#guard rejected [get 0, selfCall]
#guard rejected [get 0, .intConst .i64 0, selfCall]
#guard rejected [get 0, get 1, put 2]

end
end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Tests
