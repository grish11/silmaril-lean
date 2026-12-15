module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeEnv.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeEnv

public section

namespace Silmaril.Wasm.Wax.Full.Lower.BecomeEnv

open Elab BecomeReads Binary.MultiFnFrame.LocalReads

/-- Ordered private declarations supply the environments for one hint-free
    `become` at the caller's parameter scope. With no imports, `j` is both a
    definition ordinal and the absolute target. Explicit slots may differ even
    when the signatures agree. The entry verdict concerns the resolved expression
    alone. The bound counts its end byte, excluding entry framing. -/
theorem checked (ts : List Signature) (fs : List Decl) (ord : Ordered ts fs)
    (k : Nat) (j : Silmaril.Wasm.FuncIdx) (f g : Decl)
    (caller : fs[k]? = some f) (callee : fs[j.toNat]? = some g)
    (p : Site) (call : Call p f g) (R : Reuse) (L : Lower.GC.LEnv)
    (body : Decl → List Target.TInstr) (us : Resolve.TypeUses)
    (F : Silmaril.Wasm.Binary.Core.Forms) :
    let src := fields ts fs
    let fr := funcRefsOf src false
    let e := localScope ts fs f.sig R.remap
    let out := sections ts fs
    let xs := p.reads.map Read.idx
    Declarations ts fs R body us ∧
    out.functions[k]? = some f.slot ∧ out.funcTypes[j.toNat]? = some g.slot ∧
    ∃ tys m s,
      let info := { typeInfo tys with remap := R.remap }
      Setup ts fs f R tys m s ∧
      p.prepared f.sig.ret m s ∧ p.names info (lowerEntry f.sig) e j ∧
      p.Compiles f.sig.ret fr m s L info (lowerEntry f.sig) e us j ∧
      Validate.checkCode out (Validate.moduleCtx out false) ⟨[], tailBody xs j⟩ k = .ok () ∧
      Binary.Decode.Emits (Binary.expr (tailBody xs j)) (tailBytes xs j) ∧
      Silmaril.Wasm.Binary.Core.Expr F (tailBytes xs j) (tailCore xs j) ∧
      Binary.Decode.exprOf ⟨(tailBytes xs j).toArray⟩ = .ok (tailBody xs j) ∧
      (tailBytes xs j).length ≤ 6 * p.reads.length + 7 :=
  Proofs.Wasm.Wax.Full.Compile.Lower.BecomeEnv.checked ts fs ord k j f g caller callee p call R L body us F

end Silmaril.Wasm.Wax.Full.Lower.BecomeEnv
