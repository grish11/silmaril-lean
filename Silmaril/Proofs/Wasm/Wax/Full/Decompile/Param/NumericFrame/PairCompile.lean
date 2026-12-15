module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.PairSourceThms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.PairModule
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.PairValidate
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Function
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Closed
import Silmaril.Wasm.Wax.Full.Conditions.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody
open Conditions

variable {P : Pair} {xs ys : List Fold.Term} {us vs : List (Instr Loc)}

private theorem functionBody (A B L M) {t N} (sh : Shaped P t N us)
    (h : Body (P.entry t) (.int t) xs us) :
    ∃ is a, Stmts (P.frame t) P.table is a ∧ Back (P.frame t) P.table a (Fold.flattenList xs) ∧
      Lowers (P.frame t) N (fields P A B L M) a ∧ occInstrs N.body = [] := by
  obtain ⟨ds, js, body, eq, hd, hs, back⟩ := grammarAt (P.agrees t) h _ _ _ sh.2
  refine ⟨js, body, hs, back, ?_, eq ▸ noConditions hd hs⟩
  exact lowersAt _ _ (Lower.funcRefsOf (located P A B L M) false) rfl rfl
    (remap P A B L M) (signatures P A B) sh.1 eq hd hs

theorem compile (hn : P.name .i32 ≠ P.name .i64)
    (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs)
    {p : Module Loc} (hl : relocModule Loc.dummy p = P.ast us vs) :
    let m := P.core (Fold.flattenList xs) (Fold.flattenList ys)
    Pipeline.openConds p = [] ∧ ∃ lowered out, Lower.lowerModule p = .ok lowered ∧
      Resolve.module_ {} lowered = .ok out ∧ Pipeline.toOutput {} p = .ok out ∧
      Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] }) ∧
      (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok m := by
  obtain ⟨A, B, L, M, rfl, ha, hb, sl, sm⟩ := locate hl
  obtain ⟨_, _, hu, ⟨pu, a, ru, au⟩, low, cu⟩ := functionBody A B L M sl h
  obtain ⟨_, _, hv, ⟨pv, b, rv, av⟩, high, cv⟩ := functionBody A B L M sm g
  have lo := lower P A B L M ha hb sl.1 sm.1 hn pu pv low high
  obtain ⟨out, res, eo⟩ := resolve P ru rv
  have proj := project P au av
  rw [← eo] at proj
  refine ⟨?_, _, out, lo, res, ?_, proj, ?_, ?_⟩
  · simp [Pipeline.openConds, collect_eq_occModule, occModule, located, tyAt, fnAt, attr,
      occLocatedFields, occLocatedField, occField, occAttrs, occAttr, occOptInstr, occInstr,
      occDesc, cu, cv]
  · have val (cd) : Pipeline.validate cd out = .ok () := by
      simp only [Pipeline.validate, eo, validate P a b cd hn hu hv ru rv]
    have hm : Pipeline.moduleOptions {} = {} := rfl
    have ho : Pipeline.resolveOptions {} = {} := rfl
    simp only [Pipeline.toOutput, hm, ho, lo, res, Except.mapError, bind, Except.bind, val]
    rfl
  · simp only [Bridge.validateCore?, proj]
    exact Wasm.Validation.validate?_isSome_iff.mpr (Pair.valid hn h g)
  · simp only [RoundTrip.compileCore, lo, bind, Except.bind, res, proj]
    rfl

theorem roundTrip (hn : P.name .i32 ≠ P.name .i64)
    (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs) :
    let m := P.core (Fold.flattenList xs) (Fold.flattenList ys)
    let ast := P.ast us vs
    Wasm.Validation.ModuleValid m ∧ Convert.decompile m = .ok ast ∧
      ∃ text p lowered out, Render.render ast = .ok text ∧ parseString text = .ok p ∧
        parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = ast ∧ Pipeline.openConds p = [] ∧
        Lower.lowerModule p = .ok lowered ∧ Resolve.module_ {} lowered = .ok out ∧
        Pipeline.toOutput {} p = .ok out ∧
        Bridge.toCoreModule out.payload = .ok (m, { tableInit := [] }) ∧
        (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok m := by
  obtain ⟨s, p, hr, hp, hb, hl⟩ := Pair.parse h g
  obtain ⟨hc, lo, out, ho⟩ := compile hn h g hl
  exact ⟨Pair.valid hn h g, Pair.decompile hn h g, s, p, lo, out, hr, hp, hb, hl, hc, ho⟩

theorem pipeline (hn : P.name .i32 ≠ P.name .i64)
    (h : Body (P.entry .i32) (.int .i32) xs us) (g : Body (P.entry .i64) (.int .i64) ys vs) :
    let m := P.core (Fold.flattenList xs) (Fold.flattenList ys)
    RoundTrip.pipeline m = .ok m := by
  obtain ⟨_, hd, _, _, _, _, hr, hp, _, _, _, _, _, _, _, _, hc⟩ := roundTrip hn h g
  simp only [RoundTrip.pipeline, RoundTrip.sourcePrefix, hd, bind, Except.bind, Except.mapError,
    hr, hp, hc]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Two
