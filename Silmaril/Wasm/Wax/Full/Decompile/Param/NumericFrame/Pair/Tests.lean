module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.PairThms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallDefs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Pair.Tests

/-- The caller passes slots 2, 0, 1 to function 1. Swapping the two i32
arguments would type-check but would change both the WAX tree and the Core. -/
public theorem forward (names : Wasm.IntType → String) (hn : names .i32 ≠ names .i64) :
    let P : Pair := ⟨fun t => if t == .i32 then [.i64, .i32] else [.i32, .i64, .i32],
      fun t => if t == .i32 then [.i32, .i64] else [.i64, .i32], names⟩
    let k : Nat → Wasm.LocalIdx := fun j => ⟨Convert.idx j⟩
    let m := P.core [.localGet (k 2), .localGet (k 0), .localGet (k 1), .call (fidx 1),
      .localSet (k 3), .localGet (k 1)] [.localGet (k 1)]
    let x := fun j => Convert.mk (.get (Convert.ident (Convert.localName j)))
    let f := Convert.mk (.get (Convert.ident (Convert.funcName 1)))
    let ast := P.ast [setWax 3 (Convert.mk (.call f [x 2, x 0, x 1])), x 1] [x 1]
    Convert.decompile m = .ok ast ∧ RoundTrip.pipeline m = .ok m := by
  let P : Pair := ⟨fun t => if t == .i32 then [.i64, .i32] else [.i32, .i64, .i32],
    fun t => if t == .i32 then [.i32, .i64] else [.i64, .i32], names⟩
  let k : Nat → Wasm.LocalIdx := fun j => ⟨Convert.idx j⟩
  let x := Operand.get (k 2) (.int .i32)
  let y := Operand.get (k 0) (.int .i64)
  let z := Operand.get (k 1) (.int .i32)
  have hx : Value (P.entry .i32) x := .get _ _ rfl
  have hy : Value (P.entry .i32) y := .get _ _ rfl
  have hz : Value (P.entry .i32) z := .get _ _ rfl
  have hc := (P.agrees .i32).call (f := fidx 1) (G := P.frame .i64) (args := [x, y, z])
    rfl rfl (by simp [hx, hy, hz])
  have hr : Value (P.entry .i64) (.get (k 1) (.int .i64)) := .get _ _ rfl
  have h := Body.put (k 3) hc rfl (Body.last hz rfl)
  have g := Body.last hr rfl
  have src := decompile (P := P) hn h g
  have back := pipeline (P := P) hn h g
  exact ⟨src, back⟩

/-- Both parameter lists may be empty. Function 1 writes the result of
calling function 0 into an i32 local before returning an i64 literal. -/
public theorem nullary (a : BitVec 32) (b : BitVec 64) :
    let P : Pair := ⟨fun _ => [], fun t => if t == .i32 then [] else [.i32],
      fun t => if t == .i32 then "" else "λ"⟩
    let m := P.core [.intConst .i32 a] [.call (fidx 0), .localSet ⟨Convert.idx 0⟩, .intConst .i64 b]
    RoundTrip.pipeline m = .ok m := by
  let P : Pair := ⟨fun _ => [], fun t => if t == .i32 then [] else [.i32],
    fun t => if t == .i32 then "" else "λ"⟩
  have hc := (P.agrees .i64).call (f := fidx 0) (G := P.frame .i32) (args := []) rfl rfl (by simp)
  have h := Body.last (Value.int (C := P.entry .i32) .i32 a) rfl
  have g := Body.put ⟨Convert.idx 0⟩ hc rfl (Body.last (.int .i64 b) rfl)
  have back := pipeline (P := P) (by decide) h g
  exact back

meta section

private def mixed : Pair :=
  ⟨fun t => if t == .i32 then [.i64, .i32] else [.i32, .i64, .i32],
   fun t => if t == .i32 then [.i32, .i64] else [.i64, .i32],
   fun t => if t == .i32 then "left" else "λ\"\n"⟩

private def get (j : Nat) : Wasm.Instr := .localGet ⟨Convert.idx j⟩
private def put (j : Nat) : Wasm.Instr := .localSet ⟨Convert.idx j⟩
private def call (j : Nat) : Wasm.Instr := .call (fidx j)

private def check (a b : List Wasm.Instr) : Option Bool := do
  let m := mixed.core a b
  let (_, us) ← readFunc m 0
  let (_, vs) ← readFunc m 1
  let ast ← (Convert.decompile m).toOption
  let text ← (Render.render ast).toOption
  let p ← (parseString text).toOption
  let q ← (parseBytes text.toUTF8).toOption
  let out ← (Pipeline.toOutput {} p).toOption
  let (back, _) ← (Bridge.toCoreModule out.payload).toOption
  let core ← (RoundTrip.pipeline m).toOption
  return ast == mixed.ast us vs && p == q && (Pipeline.openConds p).isEmpty &&
    (Bridge.validateCore? out.payload).isSome && Bridge.moduleEq back m && Bridge.moduleEq core m

-- Mutual calls. The forward call is the first argument of a self-call.
#guard check [get 2, get 0, get 1, call 1, get 1, call 0]
  [get 1, get 0, call 0, put 4, get 1, put 3, get 3] == some true

-- Both i32 argument orders type-check and each recovers its own code.
#guard check [get 2, get 0, get 1, call 1, put 3, get 1] [get 1] == some true
#guard check [get 1, get 0, get 2, call 1, put 3, get 1] [get 1] == some true

private def rejected (a : List Wasm.Instr) : Bool :=
  (readFunc (mixed.core a [get 1]) 0).isNone

#guard rejected [get 2, get 0, get 1, call 2, put 3, get 1]
#guard rejected [get 0, get 2, get 1, call 1, put 3, get 1]
#guard rejected [get 2, get 0, call 1, put 3, get 1]
#guard rejected [get 2, get 0, get 1, call 1, put 2, get 1]
#guard rejected [get 4]

end
end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Pair.Tests
