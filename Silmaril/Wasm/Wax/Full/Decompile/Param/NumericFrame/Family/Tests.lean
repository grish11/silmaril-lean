module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyThms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyDefs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Family.Tests

public theorem empty : RoundTrip.pipeline ({} : Wasm.Module) = .ok {} :=
  pipeline [] (by decide) (by simp) (by simp [Typed])

@[expose] public def literal (a : BitVec 32) : Member :=
  ⟨⟨fun _ => [], .i32, []⟩, [(Operand.int .i32 a).term], [(Operand.int .i32 a).wax]⟩

public theorem one (a : BitVec 32) (name : String) :
    let fs : Family := [(name, literal a)]
    RoundTrip.pipeline fs.core = .ok fs.core := by
  apply pipeline _ (by simp) (by simp)
  simp only [Typed, List.forall_mem_singleton]
  exact Body.last (.int .i32 a) rfl

@[expose] public def slot (i : Nat) : Wasm.LocalIdx := ⟨Convert.idx i⟩

/-- Functions 0 and 2 have different signatures but the same result width.
Function 1 has no parameters. The first and last arguments to function 2
are both i32, so exchanging them preserves the type. -/
@[expose] public def three (a b : Nat) : Family :=
  let x := Operand.get (slot a) (.int .i32)
  let y := Operand.get (slot 0) (.int .i64)
  let z := Operand.get (slot b) (.int .i32)
  let c := Operand.call (fidx 2) (.int .i64) [x, y, z]
  let w := Operand.get (slot 1) (.int .i64)
  [("start", ⟨⟨fun _ => [.i64, .i32], .i64, [.i32, .i64]⟩, [c.term], [c.wax]⟩),
   ("", literal 7),
   ("λ", ⟨⟨fun _ => [.i32, .i64, .i32], .i64, [.i64, .i32]⟩, [w.term], [w.wax]⟩)]

private theorem typed (a b) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) : (three a b).Typed := by
  let fs := three a b
  let r := (fs[0]'(by simp [fs, three])).2
  let C := fs.entry r
  let x := Operand.get (slot a) (.int .i32)
  let y := Operand.get (slot 0) (.int .i64)
  let z := Operand.get (slot b) (.int .i32)
  have hx : Value C x := by rcases ha with rfl | rfl <;> exact .get _ _ rfl
  have hy : Value C y := .get _ _ rfl
  have hz : Value C z := by rcases hb with rfl | rfl <;> exact .get _ _ rfl
  have hc := (fs.agrees r).call (f := fidx 2) (G := ⟨fun _ => [.i32, .i64, .i32], .i64, [.i64, .i32]⟩)
    (args := [x, y, z]) rfl rfl (by simp [← show C = fs.entry r from rfl, hx, hy, hz])
  intro p hp
  simp only [three, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Body.last hc rfl
  · exact Body.last (.int .i32 7) rfl
  · exact Body.last (.get _ _ rfl) rfl

/-- The Core operand sequence and the WAX arguments agree in both orders. -/
public theorem forward (swap : Bool) :
    let a := if swap then 1 else 2
    let b := if swap then 2 else 1
    let fs := three a b
    let x := fun i => Convert.mk (.get (Convert.ident (Convert.localName i)))
    let c := Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName 2)))) [x a, x 0, x b])
    (fs.core.funcs[0]?).map Wasm.Func.body =
      some [.localGet (slot a), .localGet (slot 0), .localGet (slot b), .call (fidx 2)] ∧
      fs.ast[3]? = some ((⟨fun _ => [.i64, .i32], .i64, [.i32, .i64]⟩ : Frame).fieldAt 0 0 "start" [c]) ∧
      Convert.decompile fs.core = .ok fs.ast ∧ RoundTrip.pipeline fs.core = .ok fs.core := by
  let fs := three (if swap then 1 else 2) (if swap then 2 else 1)
  have h : fs.Typed := typed _ _ (by cases swap <;> simp) (by cases swap <;> simp)
  have hn : (fs.map Prod.fst).Nodup := by change ["start", "", "λ"].Nodup; decide
  have hl : fs.length ≤ 2 ^ 32 := by simp [fs, three]
  exact ⟨by cases swap <;> rfl, by cases swap <;> rfl, fs.decompile hl hn h, fs.pipeline hl hn h⟩

/-- The two admitted orders give different Core modules. -/
public theorem different : (three 2 1).core ≠ (three 1 2).core := by
  let first := fun m : Wasm.Module =>
    match m.funcs.head?.bind (fun f => f.body.head?) with
    | some (.localGet k) => k.toNat
    | _ => 0
  intro e
  have h : 2 = 1 := congrArg first e
  omega

/-- Equal signatures retain their distinct type slots. -/
public theorem repeated (names : List String) (hn : names.Nodup) (hl : names.length ≤ 2 ^ 32) :
    let fs : Family := names.map fun n => (n, literal 0)
    RoundTrip.pipeline fs.core = .ok fs.core := by
  let fs : Family := names.map fun n => (n, literal 0)
  apply pipeline fs (by simpa [fs] using hl) (by simpa [fs, Function.comp_def] using hn)
  intro p hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  exact Body.last (.int .i32 0) rfl

private meta def check (fs : Family) : Option Bool := do
  let ast ← (Convert.decompile fs.core).toOption
  let text ← (Render.render ast).toOption
  let p ← (parseString text).toOption
  let q ← (parseBytes text.toUTF8).toOption
  let out ← (Pipeline.toOutput {} p).toOption
  let (back, _) ← (Bridge.toCoreModule out.payload).toOption
  let core ← (RoundTrip.pipeline fs.core).toOption
  return ast == fs.ast && p == q && (Pipeline.openConds p).isEmpty &&
    (Bridge.validateCore? out.payload).isSome && Bridge.moduleEq back fs.core && Bridge.moduleEq core fs.core

#guard check [] == some true
#guard check [("λ\"\n", literal 0)] == some true
#guard check (three 2 1) == some true
#guard check (three 1 2) == some true
#guard check ((List.range 11).map fun i => (toString i, literal 7)) == some true

-- The forward call follows a write of a nullary call result. Function 2
-- also calls back into function 0, passing its parameters in reverse order.
#guard
  let fs := three 2 1
  let first := (fs[0]'(by simp [fs, three])).2
  let last := (fs[2]'(by simp [fs, three])).2
  let z := Operand.call (fidx 1) (.int .i32) []
  let w := Operand.call (fidx 0) (.int .i64)
    [.get (slot 1) (.int .i64), .get (slot 0) (.int .i32)]
  let caller := { first with
    terms := .node (.localSet (slot 2)) 0 [z.term] [] :: first.terms
    stmts := setWax 2 z.wax :: first.stmts }
  check [("a", caller), ("b", literal 7), ("c", { last with terms := [w.term], stmts := [w.wax] })] == some true

-- The first argument is the wrong width or outside the caller's slots.
#guard (readFunc (three 0 1).core 0).isNone
#guard (readFunc (three 4 1).core 0).isNone
#guard (check [("same", literal 1), ("same", literal 2)]).isNone

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Family.Tests
