module

public import Silmaril.Prelude.CLayout.Defs

public section
namespace Silmaril.CLayout

@[simp] theorem Record.ty_field {ι A : Type} {n : Nat} (r : Record ι n)
    (abi : A) [ABI.Aligned abi ι] : r.ty.field abi = (r.layout abi).field := rfl

end Silmaril.CLayout
