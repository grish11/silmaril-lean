module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilySourceThms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyCompile

public section

/-! # Exact Core round trip for an ordered family of integer functions

Function i uses the explicit type at i and has the export at i. The family
may be empty. Each index fits in u32 and the export strings are distinct.
Signatures may repeat. Each function chooses its parameter and local widths
and its single result independently. The typed body uses absolute local
indices and the entire ordered callee table, including forward references.

The two parser entries consume rendered WAX text. The resolved payload
satisfies the multi-function writer's structural Shell and retains all type
indices in order. The result makes no Wasm byte or execution claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Family

variable (fs : Family)

theorem compile (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup) (h : fs.Typed)
    {p : Module Loc} (hp : relocModule Loc.dummy p = fs.ast) :
    Pipeline.openConds p = [] ∧ ∃ lowered out, Lower.lowerModule p = .ok lowered ∧
      Resolve.module_ {} lowered = .ok out ∧ Pipeline.toOutput {} p = .ok out ∧
      Bridge.toCoreModule out.payload = .ok (fs.core, { tableInit := [] }) ∧
      (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok fs.core ∧
      Binary.MultiFnFrame.Shell out.payload ∧ out.payload.functions = List.range fs.length :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many.compile fs hl hn h hp

theorem roundTrip (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup) (h : fs.Typed) :
    Wasm.Validation.ModuleValid fs.core ∧ Convert.decompile fs.core = .ok fs.ast ∧
      ∃ text p lowered out, Render.render fs.ast = .ok text ∧ parseString text = .ok p ∧
        parseBytes text.toUTF8 = .ok p ∧ relocModule Loc.dummy p = fs.ast ∧ Pipeline.openConds p = [] ∧
        Lower.lowerModule p = .ok lowered ∧ Resolve.module_ {} lowered = .ok out ∧
        Pipeline.toOutput {} p = .ok out ∧
        Bridge.toCoreModule out.payload = .ok (fs.core, { tableInit := [] }) ∧
        (Bridge.validateCore? out.payload).isSome ∧ RoundTrip.compileCore p = .ok fs.core ∧
        Binary.MultiFnFrame.Shell out.payload ∧ out.payload.functions = List.range fs.length :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many.roundTrip fs hl hn h

theorem pipeline (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup) (h : fs.Typed) :
    RoundTrip.pipeline fs.core = .ok fs.core :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many.pipeline fs hl hn h

/-- Per-function recognition suffices in place of grammar derivations. -/
theorem read_pipeline (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup)
    (h : ∀ i x, fs[i]? = some x → readFunc fs.core i = some (x.2.terms, x.2.stmts)) :
    RoundTrip.pipeline fs.core = .ok fs.core := by
  apply pipeline fs hl hn
  intro x hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  exact ((fs.readFunc_iff hl hi _ _).mp (h i x hi)).1

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Family
