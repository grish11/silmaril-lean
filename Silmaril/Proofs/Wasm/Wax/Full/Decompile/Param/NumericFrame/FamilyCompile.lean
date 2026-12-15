module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilySourceThms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyLower
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyResolve
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyValidate
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyProject
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Function
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Closed
import Silmaril.Wasm.Wax.Full.Conditions.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param NumericBody Conditions

private theorem closed (rs : List Row) (h : ∀ r ∈ rs, occInstrs r.L.body = []) :
    Pipeline.openConds (located rs) = [] := by
  have go (xs : Module Loc) (hx : ∀ f ∈ xs, occLocatedField f = []) : occLocatedFields xs = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [occLocatedFields, hx x List.mem_cons_self, ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)),
        List.nil_append]
  have e : occModule (located rs) = [] := by
    apply go
    intro f hf
    simp only [located, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨r, _, rfl⟩ | ⟨r, hr, rfl⟩
    · rfl
    · simp [Row.fnField, fnAt, attr, occLocatedField, occField, occAttrs, occAttr,
        occOptInstr, occInstr, occDesc, h r hr]
  simp [Pipeline.openConds, collect_eq_occModule, e]

private structure Compiled (rs : List Row) (C : Lower.FieldCtx) (r : Row)
    (x : List Target.TInstr × List Target.BInstr) : Prop where
  typed : ∃ is, Stmts r.F (rs.map Row.F) is x.1
  plain : Plain x.1
  lowers : Lowers r.F r.L C x.1
  resolves : ResolvesBodyC rs.length r.F.slots.length x.1 x.2
  projects : Bridge.toCoreInstrs x.2 = .ok (Fold.flattenList r.key.1.2.terms)
  closed : occInstrs r.L.body = []

private theorem bodies {rs ts E} {fs : Family} (hk : rs.map Row.key = fs.zipIdx) (h : fs.Typed)
    (hf : E.functions = rs.map Row.sig) :
    ∃ (u : Row → List Target.TInstr) (v : Row → List Target.BInstr),
      ∀ r ∈ rs, Compiled rs (fields rs ts E) r (u r, v r) := by
  obtain ⟨ord, eq⟩ := order hk
  have et : fs.table = rs.map Row.F := by simp [Family.table, ← eq, Function.comp_def]
  have each (r : Row) : ∃ x, r ∈ rs → Compiled rs (fields rs ts E) r x := by
    by_cases hr : r ∈ rs
    · have mem : r.key.1 ∈ fs := eq ▸ List.mem_map_of_mem hr
      have ag := fs.agrees r.key.1.2
      rw [et] at ag
      obtain ⟨ds, js, code, e, hd, hs, pl, bb, res, back⟩ := grammarAt ag (h _ mem) _ _ _ r.body
      have lo := lowersAt (fields rs ts E) r.L (Lower.funcRefsOf (located rs) false) rfl rfl
        (remap rs ts E) (signatures ord hf) r.fn e hd hs
      refine ⟨(code, bb), fun _ => ⟨⟨js, hs⟩, pl, lo, ?_, back, e ▸ noConditions hd hs⟩⟩
      simpa using res
    · exact ⟨([], []), fun e => (hr e).elim⟩
  let x := fun r => Classical.choose (each r)
  exact ⟨fun r => (x r).1, fun r => (x r).2, fun r hr => Classical.choose_spec (each r) hr⟩

variable (fs : Family)

theorem compile (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup) (h : fs.Typed)
    {p : Module Loc} (hp : relocModule Loc.dummy p = fs.ast) :
    Pipeline.openConds p = [] ∧ ∃ lowered out, Lower.lowerModule p = .ok lowered ∧
      Resolve.module_ {} lowered = .ok out ∧ Pipeline.toOutput {} p = .ok out ∧
      Bridge.toCoreModule out.payload = .ok (fs.core, { tableInit := [] }) ∧
      (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok fs.core ∧
      Binary.MultiFnFrame.Shell out.payload ∧ out.payload.functions = List.range fs.length := by
  obtain ⟨rs, hk, rfl⟩ := locate hp
  obtain ⟨ord, eq⟩ := order hk
  have names : (rs.map Row.name).Nodup := by simpa [← eq, Function.comp_def] using hn
  obtain ⟨ts, E, he, eg, hf, ee, ed⟩ := collect rs
  obtain ⟨u, v, c⟩ := bodies (ts := ts) hk h hf
  have lo := lower rs ts E u ord names he eg ee ed (fun r hr => (c r hr).lowers) (fun r hr => (c r hr).plain)
  have res : Resolved rs u v := fun r hr => (c r hr).resolves
  obtain ⟨out, ro, eo⟩ := resolve rs u v ord res
  have proj := project hk hl (fun r hr => (c r hr).projects)
  rw [← eo] at proj
  refine ⟨closed rs (fun r hr => (c r hr).closed), _, out, lo, ro, ?_, proj, ?_, ?_, ?_, ?_⟩
  · have val (cd) : Pipeline.validate cd out = .ok () := by
      simp only [Pipeline.validate, eo, validate rs v cd ord names res (fun r hr => (c r hr).typed)]
    have hm : Pipeline.moduleOptions {} = {} := rfl
    have ho : Pipeline.resolveOptions {} = {} := rfl
    simp only [Pipeline.toOutput, hm, ho, lo, ro, Except.mapError, bind, Except.bind, val]
    rfl
  · simp only [Bridge.validateCore?, proj]
    exact Wasm.Validation.validate?_isSome_iff.mpr (fs.valid hl hn h)
  · simp only [RoundTrip.compileCore, lo, bind, Except.bind, ro, proj]
    rfl
  · rw [eo]; exact shell rs v
  · rw [eo, ← eq, List.length_map]; exact ord

theorem roundTrip (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup) (h : fs.Typed) :
    Wasm.Validation.ModuleValid fs.core ∧ Convert.decompile fs.core = .ok fs.ast ∧
      ∃ text p lowered out, Render.render fs.ast = .ok text ∧ parseString text = .ok p ∧
        parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = fs.ast ∧ Pipeline.openConds p = [] ∧
        Lower.lowerModule p = .ok lowered ∧ Resolve.module_ {} lowered = .ok out ∧
        Pipeline.toOutput {} p = .ok out ∧
        Bridge.toCoreModule out.payload = .ok (fs.core, { tableInit := [] }) ∧
        (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok fs.core ∧
        Binary.MultiFnFrame.Shell out.payload ∧ out.payload.functions = List.range fs.length := by
  obtain ⟨s, p, hr, hp, hb, ep⟩ := fs.parse h
  obtain ⟨hc, lo, out, ho⟩ := compile fs hl hn h ep
  exact ⟨fs.valid hl hn h, fs.decompile hl hn h, s, p, lo, out, hr, hp, hb, ep, hc, ho⟩

theorem pipeline (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup) (h : fs.Typed) :
    RoundTrip.pipeline fs.core = .ok fs.core := by
  obtain ⟨_, hd, _, _, _, _, hr, hp, _, _, _, _, _, _, _, _, hc, _⟩ := roundTrip fs hl hn h
  simp only [RoundTrip.pipeline, RoundTrip.sourcePrefix, hd, bind, Except.bind, Except.mapError, hr, hp, hc]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many
