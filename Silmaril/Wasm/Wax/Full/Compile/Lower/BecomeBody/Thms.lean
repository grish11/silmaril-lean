module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeBody.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeBody

public section

namespace Silmaril.Wasm.Wax.Full.Lower.BecomeBody

open BecomeEnv BecomeReads

/-- A private caller whose body is exactly one hint-free `become` passes
    the production sequence and function end checks. The complete typed body
    lowers without added locals and resolves to the checked tail-call entry.
    The other bodies are unrestricted. No module compilation is assumed. -/
theorem checked (ts : List Signature) (fs : List Decl) (ord : Ordered ts fs)
    (k : Nat) (j : Silmaril.Wasm.FuncIdx) (f g : Decl)
    (caller : fs[k]? = some f) (callee : fs[j.toNat]? = some g)
    (p : Site) (call : Call p f g) (src : f.body = [p.source])
    (R : Reuse) (L : Lower.GC.LEnv) (us : Resolve.TypeUses)
    (F : Silmaril.Wasm.Binary.Core.Forms) :
    Compiles ts fs k j f g p R L us F :=
  Proofs.Wasm.Wax.Full.Compile.Lower.BecomeBody.checked ts fs ord k j f g caller callee p call src R L us F

end Silmaril.Wasm.Wax.Full.Lower.BecomeBody
