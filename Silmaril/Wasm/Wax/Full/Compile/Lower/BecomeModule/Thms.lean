module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeModule.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeModule

public section

namespace Silmaril.Wasm.Wax.Full.Lower.BecomeModule

open BecomeEnv

/-- With one hint-free direct tail call per private definition, the assembled
    payload passes the production module checker with custom descriptors off.
    Every code ordinal has the exact entry from the two function drivers and
    body resolution. Repeated reads and distinct equal-signature slots are
    allowed. The byte bound in `BecomeBody.Compiles` is per expression.
    This does not assert that a module driver emits the payload. -/
theorem checked (ts : List Signature) (fs : List Decl) (ord : Ordered ts fs)
    (calls : Decl → Tail) (bodies : Bodies fs calls) (R : Reuse) (L : Lower.GC.LEnv)
    (us : Resolve.TypeUses) (F : Silmaril.Wasm.Binary.Core.Forms) :
    let out := payload ts fs calls
    (∀ k f, fs[k]? = some f →
      out.code[k]? = some (calls f).entry ∧
      ∃ g, fs[(calls f).target.toNat]? = some g ∧
        BecomeBody.Compiles ts fs k (calls f).target f g (calls f).site R L us F) ∧
    Validate.checkCodes out (Validate.moduleCtx out false) out.code.zipIdx = .ok () ∧
    Validate.checkModule out false = .ok :=
  Proofs.Wasm.Wax.Full.Compile.Lower.BecomeModule.checked ts fs ord calls bodies R L us F

end Silmaril.Wasm.Wax.Full.Lower.BecomeModule
