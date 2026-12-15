module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Context
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Core
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Source
import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSig.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody

private theorem types (P : Pair) (a b) :
    defaultCheckers.types? {} (P.core a b).types = some P.context.types :=
  types_sigs [(P.frame .i32).sig .i32, (P.frame .i64).sig .i64]

private theorem select (P : Pair) (t) :
    P.context.type? (tyIdx (P.frame t).result) = some (sigDef ((P.frame t).sig (P.frame t).result)) := by
  cases t <;> rfl

private theorem context (P : Pair) (a b) :
    Stack.moduleContext? (P.core a b) = some P.context := by
  unfold Stack.moduleContext?
  simp only [types, Option.bind_eq_bind, Option.bind_some]
  with_unfolding_all rfl

private theorem state (P : Pair) (t) (code) :
    Stack.funcState? P.context ((P.frame t).func code) = some ⟨P.entry t, [], false⟩ :=
  funcStateAt _ code (select P t)

theorem readFunc_iff (P : Pair) (a b t xs ws) :
    readFunc (P.core a b) (tyNum t) = some (xs, ws) ↔
      Body (P.entry t) (.int t) xs ws ∧ Fold.flattenList xs = (if t = .i32 then a else b) := by
  have hf : (P.core a b).funcs[tyNum t]? = some ((P.frame t).func (if t = .i32 then a else b)) := by
    cases t <;> rfl
  simp only [readFunc, hf, context, state, Option.bind_eq_bind, Option.bind_some]
  exact read_iff

variable {P : Pair} {xs ys : List Fold.Term} {us vs : List (Instr Loc)}

theorem valid (hn : P.name .i32 ≠ P.name .i64)
    (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs) :
    ModuleValid (P.core (Fold.flattenList xs) (Fold.flattenList ys)) := by
  apply validate?_isSome_iff.mp
  let m := P.core (Fold.flattenList xs) (Fold.flattenList ys)
  have ht : defaultCheckers.types? {} m.types = some P.context.types := types P _ _
  have hm : moduleCtx m (moduleCtx' m P.context.types [] P.context.funcs) [] [] [] [] [] =
      P.context := by with_unfolding_all rfl
  have hf : m.funcs.mapM (fun f => ({ types := P.context.types } : Context).type? f.type) =
      some P.context.funcs := rfl
  have hg : defaultCheckers.globals? (moduleCtx' m P.context.types [] P.context.funcs) [] =
      some [] := by with_unfolding_all rfl
  have hall : allPairs (defaultCheckers.func P.context) m.funcs P.context.funcs = true := by
    have u := checkFunction (select P .i32) h
    have v := checkFunction (select P .i64) g
    exact Bool.and_eq_true_iff.mpr ⟨u, Bool.and_eq_true_iff.mpr ⟨v, rfl⟩⟩
  change (validate? m).isSome
  unfold validate? checkModule?
  simp only [ht, Option.bind_eq_bind, Option.bind_some, show m.imports = [] from rfl,
    List.mapM_nil, Option.pure_def, hf, show m.tags = [] from rfl,
    show m.globals = [] from rfl, hg, show m.tables = [] from rfl, show m.elems = [] from rfl,
    List.map_nil, hm, hall, show m.memories = [] from rfl, show m.data = [] from rfl,
    show m.start = none from rfl, List.all_nil, Option.all_none, allPairs, Bool.and_true,
    ↓reduceIte]
  have nd : (m.exports.map Wasm.Export.name).Nodup := by change [P.name .i32, P.name .i64].Nodup; simp [hn]
  simp only [nd, ↓reduceIte]
  with_unfolding_all rfl

theorem decompile (hn : P.name .i32 ≠ P.name .i64)
    (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs) :
    Convert.decompile (P.core (Fold.flattenList xs) (Fold.flattenList ys)) = .ok (P.ast us vs) := by
  let m := P.core (Fold.flattenList xs) (Fold.flattenList ys)
  obtain ⟨v, hv⟩ := Input.ofModule_ok_iff.mpr (valid hn h g)
  change Input.ofModule m = .ok v at hv
  have hc : Stack.moduleContext? m = some P.context := context P _ _
  have fs : m.funcs = [(P.frame .i32).func (Fold.flattenList xs),
      (P.frame .i64).func (Fold.flattenList ys)] := rfl
  have fold : Stack.foldModule? m = some [xs, ys] := by
    simp only [Stack.foldModule?, hc, Option.bind_eq_bind, Option.bind_some, fs,
      List.mapM_cons, Stack.foldFunc?, state, Option.map_some, List.mapM_nil]
    change some [Fold.fold _ _ (Fold.flattenList xs), Fold.fold _ _ (Fold.flattenList ys)] = _
    rw [(production h).2.1, (production g).2.1]
  have field (t : Wasm.IntType) {x w} (body : Body (P.entry t) (.int t) x w) :
      Convert.funcField m (tyNum t) ((P.frame t).func (Fold.flattenList x)) x =
        .ok ((P.frame t).field (tyNum t) (P.name t) w) := by
    apply convertField (F := P.frame t) body
    all_goals cases t <;> with_unfolding_all rfl
  have f := field .i32 h
  have k := field .i64 g
  simp only [tyNum] at f k
  have ex : Convert.loweredExports m 0 0 = m.exports := by with_unfolding_all rfl
  have tys : m.types.zipIdx = [(sigRec ((P.frame .i32).sig .i32), 0),
      (sigRec ((P.frame .i64).sig .i64), 1)] := rfl
  have funcs : (m.funcs.zip [xs, ys]).zipIdx =
      [(((P.frame .i32).func (Fold.flattenList xs), xs), 0),
       (((P.frame .i64).func (Fold.flattenList ys), ys), 1)] := rfl
  change Convert.decompile m = _
  unfold Convert.decompile
  simp only [hv, fold, show m.importedFunctions = [] from rfl, show m.imports = [] from rfl,
    show m.globals = [] from rfl, show m.start = none from rfl, List.length_nil,
    List.filter_nil, ex, beq_self_eq_true, tys, List.mapM_cons, typeField_sig,
    show m.memories = [] from rfl, List.zipIdx_nil, bind, Except.bind, pure, Except.pure,
    List.foldlM_nil, List.mapM_nil, funcs, Nat.zero_add, f, k]
  rfl

theorem parse (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs) :
    ∃ text p, Render.render (P.ast us vs) = .ok text ∧ parseString text = .ok p ∧
      parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = P.ast us vs := by
  obtain ⟨a, x, ha, ea⟩ := type_field (P.frame .i32) .i32
  obtain ⟨b, y, hb, eb⟩ := type_field (P.frame .i64) .i64
  obtain ⟨c, z, hc, ec⟩ := function_field (P.agrees .i32) 0 (P.name .i32) h
  obtain ⟨d, w, hd, ed⟩ := function_field (P.agrees .i64) 1 (P.name .i64) g
  have ht : [a.target, b.target, c.target, d.target] = P.ast us vs := by rw [ea, eb, ec, ed]; rfl
  obtain ⟨text, p, hr, hp, hl⟩ := FieldRoundTrip.parseString_render_fields
    [(a, x), (b, y), (c, z), (d, w)] (by simp [ha, hb, hc, hd])
  simp only [List.map_cons, List.map_nil, ht] at hr hl
  exact ⟨text, p, hr, hp, hp, hl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two
