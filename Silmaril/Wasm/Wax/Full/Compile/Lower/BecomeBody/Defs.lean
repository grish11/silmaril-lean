module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeEnv.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Lower.BecomeBody

open Elab BecomeEnv BecomeReads Binary.MultiFnFrame.LocalReads

/-- The caller's singleton body, through both function drivers and body
    resolution. The entry is checked against the declaration sections. -/
def Compiles (ts : List Signature) (fs : List Decl) (k : Nat) (j : Silmaril.Wasm.FuncIdx)
    (f g : Decl) (p : Site) (R : Reuse) (L : Lower.GC.LEnv) (us : Resolve.TypeUses)
    (F : Silmaril.Wasm.Binary.Core.Forms) : Prop :=
  let cfg := configWith (funcRefsOf (fields ts fs) false)
  let out := sections ts fs
  let xs := p.reads.map Read.idx
  let a := f.sig.ps.length
  let r := f.sig.ret.toList.length
  let is := [p.typed (a + r)]
  out.functions[k]? = some f.slot ∧ out.funcTypes[j.toNat]? = some g.slot ∧
  ∃ tys m s,
    let info := { typeInfo tys with remap := R.remap }
    let store := (p.after f.sig.ret s).store
    Setup ts fs f R tys m s ∧
    Elab.run m (elabFuncWith cfg (f.sig.source.params.map (·.desc))
      f.sig.source.results f.body f.id.loc) = .ok (is, store) ∧
    store.nodes.size = a + r + p.reads.length + r ∧
    lowerFuncWith (lanesWith L) ⟨store, info⟩ f.id (some f.sig.id) (some f.sig.source) is [] =
      .ok (.func (some f.name) (f.useType R.remap) [] (p.text info) [] none) ∧
    Resolve.resolveBody (localScope ts fs f.sig R.remap) us (p.text info) =
      .ok (tailBody xs j, us) ∧
    Target.detachHints (tailBody xs j) = (tailBody xs j, []) ∧
    Validate.checkCode out (Validate.moduleCtx out false) ⟨[], tailBody xs j⟩ k = .ok () ∧
    Binary.Decode.Emits (Binary.expr (tailBody xs j)) (tailBytes xs j) ∧
    Silmaril.Wasm.Binary.Core.Expr F (tailBytes xs j) (tailCore xs j) ∧
    Binary.Decode.exprOf ⟨(tailBytes xs j).toArray⟩ = .ok (tailBody xs j) ∧
    (tailBytes xs j).length ≤ 6 * p.reads.length + 7

end Silmaril.Wasm.Wax.Full.Lower.BecomeBody
