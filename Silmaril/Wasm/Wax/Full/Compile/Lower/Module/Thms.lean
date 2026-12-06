module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Flatten

@[expose] public section

/-! # Module lowering: equations of the conditional flattenings

`flattenConditionals` and `flattenSelected` are total, by mutual structural recursion
over the nested field lists. These are their checked equations:

* the one-pass `flatMap` equations that defined them before, so order and the
  missing-selection behaviour (a conditional the selection does not reach contributes
  nothing) are unchanged;
* distribution over `++`;
* the identity on a module without conditional fields, the case of the lowering's
  condition-free inputs.

Proofs are in `Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Flatten`.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

theorem flattenConditionals_eq (fs : List (Located (ModuleField Loc))) :
    flattenConditionals fs = fs.flatMap fun f => match f.desc with
      | .conditional _ th el =>
        flattenConditionals th.desc ++ ((el.map (flattenConditionals ·.desc)).getD [])
      | _ => [f] :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenConditionals_eq fs

theorem flattenSelected_eq (sel : Selection) (fs : List (Located (ModuleField Loc))) :
    flattenSelected sel fs = fs.flatMap fun f => match f.desc with
      | .conditional _ th el => match sel f.loc with
        | some true => flattenSelected sel th.desc
        | some false => ((el.map (flattenSelected sel ·.desc)).getD [])
        | none => []
      | _ => [f] :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenSelected_eq sel fs

theorem flattenConditionals_append (a b : List (Located (ModuleField Loc))) :
    flattenConditionals (a ++ b) = flattenConditionals a ++ flattenConditionals b :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenConditionals_append a b

theorem flattenSelected_append (sel : Selection) (a b : List (Located (ModuleField Loc))) :
    flattenSelected sel (a ++ b) = flattenSelected sel a ++ flattenSelected sel b :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenSelected_append sel a b

/-- On a module without conditional fields, flattening is the identity. -/
theorem flattenConditionals_of_hasConditionalField {m : Module Loc}
    (h : hasConditionalField m = false) : flattenConditionals m = m :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenConditionals_of_hasConditionalField h

/-- On a module without conditional fields, every selection keeps every field. -/
theorem flattenSelected_of_hasConditionalField (sel : Selection) {m : Module Loc}
    (h : hasConditionalField m = false) : flattenSelected sel m = m :=
  Proofs.Wasm.Wax.Full.Compile.Lower.Flatten.flattenSelected_of_hasConditionalField sel h

end Silmaril.Wasm.Wax.Full.Lower
