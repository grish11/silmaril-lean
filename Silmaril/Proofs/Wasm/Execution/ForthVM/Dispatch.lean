module

public import Silmaril.Wasm.Execution.ForthVM.Defs
public import Silmaril.Wasm.Execution.Core.Step
import Silmaril.Wasm.Execution.Core.Properties

/-! Pure operand prefixes and conditional dispatch in an arbitrary frame. -/

public section
namespace Silmaril.Wasm.Execution.ForthVM.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s s' : Store H}
  {f f' : Frame} {c : Cell} {st : Stack} {idx : FuncIdx} {ext : Expr}

private abbrev Produces (P : Profile) (host : HostSemantics H) (s : Store H) (f : Frame)
    (e : Expr) (vs : List Val) := EvalExpr P host s f e s f vs

private theorem pre {e rest : Expr} {vs : List Val} {dest : Config H}
    (h : Produces P host s f e vs)
    (k : Steps P host ⟨s, f, vals vs ++ expression rest⟩ dest) :
    Steps P host ⟨s, f, expression (e ++ rest)⟩ dest := by
  apply Relation.ReflTransGen.trans _ k
  simpa [expression, vals] using (Steps.ctxtInstrs (vs := []) (rest := expression rest) h)

private theorem seq {e e' : Expr} {vs vs' : List Val}
    (h : Produces P host s f e vs) (k : Produces P host s f e' vs') :
    Produces P host s f (e ++ e') (vs ++ vs') := by
  apply pre h
  simpa using (Steps.ctxtInstrs (vs := vs) (rest := []) k)

private theorem get (x : LocalIdx) (v : Val) (h : f.local? x = some (some v)) :
    Produces P host s f [.localGet x] [v] :=
  (Step.variable (.localGet h)).steps

private theorem const (x : Cell) : Produces P host s f [.intConst .i32 x] [.i32 x] := .refl

private theorem bin {e e' : Expr} {x y z : Cell} {op : IntBinOp}
    (h : Produces P host s f e [.i32 x]) (k : Produces P host s f e' [.i32 y])
    (hop : intBinOp .i32 op x y = .ok z) :
    Produces P host s f (e ++ e' ++ [.intBinOp .i32 op]) [.i32 z] :=
  pre (seq h k) (Step.numeric (.intBinOp hop)).steps

private theorem operand (hf : f.locals.take 4 = (args c st).map some) (a : Operand) :
    Produces P host s f a.emit [.i32 (a.read c st)] := by
  have atIdx (i : Nat) (hi : i < 4) :
      f.locals[i]? = ((args c st).map some)[i]? := by
    rw [← hf, List.getElem?_take, ite_eq_left hi]
  have c₀ := get (P := P) (host := host) (s := s) ⟨0⟩ (.i32 c) (atIdx 0 (by decide))
  have x := get (P := P) (host := host) (s := s) ⟨1⟩ (.i32 st.top) (atIdx 1 (by decide))
  have y := get (P := P) (host := host) (s := s) ⟨2⟩ (.i32 st.second) (atIdx 2 (by decide))
  have hd := bin c₀ (const 15) (op := .and) (z := digit c) rfl
  cases a with
  | code => exact c₀
  | top => exact x
  | second => exact y
  | depth => exact get ⟨3⟩ _ (atIdx 3 (by decide))
  | digit => exact hd
  | literal => exact bin hd (const 8) (op := .sub) rfl
  | sum => exact bin y x (op := .add) rfl
  | difference => exact bin y x (op := .sub) rfl
  | product => exact bin y x (op := .mul) rfl

private theorem shift (hf : f.locals.take 4 = (args c st).map some) :
    Produces P host s f advance [.i32 (remaining c)] :=
  bin (operand hf .code) (const 4) (op := .shr .unsigned) rfl

private theorem label_result (r : Result) :
    Step P host ⟨s, f, [.label 1 [] r.toAdmin]⟩ ⟨s, f, r.toAdmin⟩ := by
  cases r with
  | values vs => exact .labelVals
  | trap => exact .trapLabel
  | throw a => exact .throwRefLabel

private theorem block_result {body : Expr} {r : Result}
    (h : Steps P host ⟨s, f, expression body⟩ ⟨s', f', r.toAdmin⟩) :
    Steps P host ⟨s, f, [.plain (.block (.value i64) body)]⟩ ⟨s', f', r.toAdmin⟩ := by
  apply Relation.ReflTransGen.head _ ((Steps.label h).tail (label_result r))
  exact .block (vs := []) (t₁ := []) (t₂ := [.num (.int .i64)]) rfl rfl

private theorem test_result {e yes no : Expr} {x k : Cell} {r : Result}
    (h : Produces P host s f e [.i32 x])
    (cont : Steps P host ⟨s, f, expression (if x = k then yes else no)⟩
      ⟨s', f', r.toAdmin⟩) :
    Steps P host
      ⟨s, f, expression (e ++ [.intConst .i32 k, .intRelOp .i32 .eq, .if_ (.value i64) yes no])⟩
      ⟨s', f', r.toAdmin⟩ := by
  apply pre h
  have rel : Step P host
      ⟨s, f, [constI32 x, constI32 k, .plain (.intRelOp .i32 .eq)]⟩
      ⟨s, f, [constI32 (intRelOp .i32 .eq x k)]⟩ := .numeric .intRelOp
  have branch := Steps.ctxtInstrs (vs := []) (rest := [.plain (.if_ (.value i64) yes no)]) rel.steps
  apply Relation.ReflTransGen.trans branch
  by_cases eq : x = k
  · rw [ite_eq_left eq] at cont
    have hc : intRelOp .i32 .eq x k ≠ 0 := by
      change bool32 (x == k) ≠ 0
      simp [bool32, eq]
    exact .head (Step.ifTrue hc) (block_result cont)
  · rw [ite_eq_right eq] at cont
    have hc : intRelOp .i32 .eq x k = 0 := by
      change bool32 (x == k) = 0
      simp [bool32, eq]
    rw [hc]
    exact .head Step.ifFalse (block_result cont)

private theorem extend {x : Cell} :
    Step P host ⟨s, f, [constI32 x, .plain (.convert (.extend .unsigned))]⟩
      ⟨s, f, [.plain (.intConst .i64 (x.setWidth 64))]⟩ := by
  apply Step.numeric
  apply NumericStep.convert (op := .extend .unsigned)
  unfold convertP
  cases P.nan with
  | canonical => rfl
  | spec => exact convertRel_self (.extend .unsigned) x

private theorem select_steps (tree : Dispatch) {r : Result}
    (hf : f.locals.take 4 = (args c st).map some)
    (h : Steps P host ⟨s, f, resume idx ext c (tree.select c st)⟩ ⟨s', f', r.toAdmin⟩) :
    Steps P host ⟨s, f, expression (tree.emit idx ext)⟩ ⟨s', f', r.toAdmin⟩ := by
  have read := operand (P := P) (host := host) (s := s) hf
  have shr := shift (P := P) (host := host) (s := s) hf
  induction tree with
  | test a k yes no iy ineg =>
    apply test_result (read a)
    by_cases eq : a.read c st = k
    · rw [ite_eq_left eq]
      exact iy (by simpa only [Dispatch.select, ite_eq_left eq] using h)
    · rw [ite_eq_right eq]
      exact ineg (by simpa only [Dispatch.select, ite_eq_right eq] using h)
  | value => exact pre (rest := [.convert (.extend .unsigned)]) (read .top) (.head extend h)
  | refuse _ | external => exact h
  | skip =>
    exact pre (rest := [.call idx]) (seq (seq (seq shr (read .top)) (read .second)) (read .depth)) h
  | empty =>
    exact pre (rest := [.call idx]) (seq (seq (seq shr (const 0)) (const 0)) (const 0)) h
  | one x =>
    have k := pre (rest := [.call idx]) (seq (seq (seq shr (read x)) (const 0)) (const 1)) h
    simp only [Dispatch.emit, List.append_assoc, List.cons_append, List.nil_append] at k ⊢
    exact k
  | two x y =>
    have k := pre (rest := [.call idx]) (seq (seq (seq shr (read x)) (read y)) (const 2)) h
    simp only [Dispatch.emit, List.append_assoc, List.cons_append, List.nil_append] at k ⊢
    exact k

theorem dispatch_steps {r : Result} (hf : f.locals.take 4 = (args c st).map some)
    (h : Steps P host ⟨s, f, resume idx ext c (action c st)⟩ ⟨s', f', r.toAdmin⟩) :
    Steps P host ⟨s, f, expression (dispatchCode idx ext)⟩ ⟨s', f', r.toAdmin⟩ :=
  select_steps dispatch hf h

theorem entry_steps {x : Cell} {dest : Config H}
    (hf : f.locals.take 2 = [some (.i32 c), some (.i32 x)])
    (h : Steps P host ⟨s, f, vals (args c (.one x)) ++ [.plain (.call idx)]⟩ dest) :
    Steps P host ⟨s, f, expression (entryBody idx)⟩ dest := by
  have hi (j : Nat) (hj : j < 2) :
      f.locals[j]? = [some (.i32 c), some (.i32 x)][j]? := by
    rw [← hf, List.getElem?_take, ite_eq_left hj]
  have hc := get (P := P) (host := host) (s := s) ⟨0⟩ (.i32 c) (hi 0 (by decide))
  have hx := get (P := P) (host := host) (s := s) ⟨1⟩ (.i32 x) (hi 1 (by decide))
  exact pre (rest := [.call idx]) (seq (seq (seq hc hx) (const 0)) (const 1)) h

end Silmaril.Wasm.Execution.ForthVM.Proofs
