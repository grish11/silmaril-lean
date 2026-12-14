module

public import Silmaril.Proofs.Wasm.Execution.ForthLinked.Call

/-! The interpreter checks depth before dispatching to the imported function. -/

public section
namespace Silmaril.Proofs.Wasm.Execution.ForthLinked

open Silmaril.Wasm Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.Execution.ForthLinked Silmaril.Wasm.Numerics
open ForthVM (Cell Stack args remaining)

variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {s t u : Store H} {f : Frame} {a b : Nat} {r : Result}
  {c x y : Cell} {tail : Option Cell}

abbrev frame (a b : Nat) (c : Cell) (st : Stack) : Frame :=
  Frame.forCall (modInst a b) (args c st) []

theorem get {i : LocalIdx} {x : Cell} (hx : f.local? i = some (some (.i32 x)))
    (vs : List Val) (rest : List Admin) :
    Steps P host ⟨s, f, vals vs ++ [.plain (.localGet i)] ++ rest⟩
      ⟨s, f, vals vs ++ [constI32 x] ++ rest⟩ :=
  (Step.variable (.localGet hx)).steps.ctxtInstrs

private theorem branch {d : Cell} (hd : f.local? ⟨3⟩ = some (some (.i32 d)))
    (body : Steps P host ⟨s, f, expression (if d = 0 then [.intConst .i64 (-2)] else applyWord)⟩
      ⟨t, f, r.toAdmin⟩) :
    Steps P host ⟨s, f, expression external⟩ ⟨t, f, r.toAdmin⟩ := by
  let bt := BlockType.value ForthVM.i64
  let err : Expr := [.intConst .i64 (-2)]
  let selected := if d = 0 then err else applyWord
  have choose : Step P host ⟨s, f, [constI32 d, .plain (.if_ bt applyWord err)]⟩
      ⟨s, f, [.plain (.block bt selected)]⟩ := by
    by_cases h : d = 0
    · subst d; exact .ifFalse
    · rw [show selected = applyWord from ite_eq_right h]; exact .ifTrue h
  have enter : Step P host ⟨s, f, [.plain (.block bt selected)]⟩
      ⟨s, f, [.label 1 [] (expression selected)]⟩ :=
    .block (vs := []) (t₁ := []) (t₂ := [f.module.instVal ForthVM.i64]) rfl rfl
  exact (((get hd [] _).tail choose).tail enter).trans (body.label.tail exitLabel)

theorem empty_steps :
    Steps P host ⟨s, frame a b c .empty, expression external⟩
      ⟨s, frame a b c .empty, vals [.i64 (-2)]⟩ :=
  branch (d := 0) (r := .values [.i64 (-2)]) rfl .refl

private def after : List Admin := expression [.localGet ⟨2⟩, .localGet ⟨3⟩, .call ⟨2⟩]

/-- Keep the remaining code below the operand as the imported function runs. -/
private theorem through_call {w : Result} (hi : Installed s a b)
    (run : Steps P host (invoke s a [.i32 x]) ⟨t, {}, w.toAdmin⟩)
    (cont : Steps P host
      ⟨t, frame a b c (nonempty x tail), [constI32 (remaining c)] ++ w.toAdmin ++ after⟩
      ⟨u, frame a b c (nonempty x tail), r.toAdmin⟩) :
    Steps P host ⟨s, frame a b c (nonempty x tail), expression external⟩
      ⟨u, frame a b c (nonempty x tail), r.toAdmin⟩ := by
  let f := frame a b c (nonempty x tail)
  have hd : (nonempty x tail).depth ≠ 0 := by cases tail <;> simp [nonempty, Stack.depth]
  apply branch (d := (nonempty x tail).depth) rfl
  rw [ite_eq_right hd]
  obtain ⟨fi, hf⟩ := hi.wordAt
  have call := call_steps (idx := ⟨0⟩) (f := f) rfl hf run
  have hx : f.local? ⟨1⟩ = some (some (.i32 x)) := by cases tail <;> rfl
  have shift : Step P host ⟨s, f,
      [constI32 c, constI32 4, .plain (.intBinOp .i32 (.shr .unsigned))]⟩
      ⟨s, f, [constI32 (remaining c)]⟩ :=
    .numeric (.intBinOp (t := .i32) (op := .shr .unsigned) rfl)
  exact (get (f := f) (i := ⟨0⟩) (x := c) rfl [] _).trans <|
    (shift.steps.ctxtInstrs (vs := []) (rest := _)).trans <|
    (get hx [.i32 (remaining c)] _).trans <|
    (call.ctxtInstrs (vs := [.i32 (remaining c)]) (rest := after)).trans cont

theorem word_steps (hi : Installed s a b)
    (run : Steps P host (invoke s a [.i32 x]) ⟨t, {}, vals [.i32 y]⟩)
    (rest : Steps P host
      ⟨t, frame a b c (nonempty x tail),
        vals (args (remaining c) (nonempty y tail)) ++ [.plain (.call ⟨2⟩)]⟩
      ⟨u, frame a b c (nonempty x tail), r.toAdmin⟩) :
    Steps P host ⟨s, frame a b c (nonempty x tail), expression external⟩
      ⟨u, frame a b c (nonempty x tail), r.toAdmin⟩ := by
  apply through_call (w := .values [.i32 y]) hi run
  let f := frame a b c (nonempty x tail)
  let st := nonempty y tail
  have hs : f.local? ⟨2⟩ = some (some (.i32 st.second)) := by cases tail <;> rfl
  have hd : f.local? ⟨3⟩ = some (some (.i32 st.depth)) := by cases tail <;> rfl
  have ht : (nonempty y tail).top = y := by cases tail <;> rfl
  rw [args, ht] at rest
  exact (get hs [.i32 (remaining c), .i32 y] _).trans <|
    (get hd [.i32 (remaining c), .i32 y, .i32 st.second] _).trans rest

theorem abrupt_steps (hi : Installed s a b) (hr : r = .trap ∨ ∃ tag, r = .throw tag)
    (run : Steps P host (invoke s a [.i32 x]) ⟨t, {}, r.toAdmin⟩) :
    Steps P host ⟨s, frame a b c (nonempty x tail), expression external⟩
      ⟨t, frame a b c (nonempty x tail), r.toAdmin⟩ := by
  apply through_call hi run
  rcases hr with rfl | ⟨tag, rfl⟩
  · exact (Step.trapInstrs (vs := [.i32 (remaining c)]) (.inl (by simp))).steps
  · exact (Step.throwRefInstrs (vs := [.i32 (remaining c)]) (.inl (by simp))).steps

end Silmaril.Proofs.Wasm.Execution.ForthLinked
