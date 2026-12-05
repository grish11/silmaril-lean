module

public import Silmaril.Logic.ACL2.Translated.Recursive.Defs

@[expose] public section

/-!
The two profile cases, pinned. The pure CDR-recursive profile (`oldTerm`, `lowerBody`) rejects
quoted integers and BINARY-+ calls, as it did before the shared lowering. A profile with `integers`
and `plus` accepts them, and a BINARY-+ call is a body context ahead of the old-term fallback.
-/

namespace Silmaril.Logic.ACL2.Translated.Recursive

variable {S : Signature} {scope : List Name}

theorem oldTerm_integer {value : Int} (c : Checked S scope (.quote (.integer value))) :
    oldTerm c = none := by
  cases c; rfl

theorem lowerBody_integer (members : Signature) {value : Int}
    (c : Checked S scope (.quote (.integer value))) : lowerBody members c = none := by
  cases c; rfl

theorem oldTerm_binaryAdd {lhs rhs : Raw} (named : Primitive.binaryAdd.name = Primitive.binaryAdd.name)
    (binary : (RawArgs.cons lhs (.cons rhs .nil)).arity = 2) (left : Checked S scope lhs)
    (right : Checked S scope rhs) :
    oldTerm (.call (.primitive .binaryAdd named binary) (.cons left (.cons right .nil))) = none :=
  rfl

theorem lowerBody_binaryAdd (members : Signature) {lhs rhs : Raw}
    (named : Primitive.binaryAdd.name = Primitive.binaryAdd.name)
    (binary : (RawArgs.cons lhs (.cons rhs .nil)).arity = 2) (left : Checked S scope lhs)
    (right : Checked S scope rhs) :
    lowerBody members (.call (.primitive .binaryAdd named binary) (.cons left (.cons right .nil))) =
      none :=
  rfl

variable (P : Profile)

theorem oldTermWith_integer {value : Int} (c : Checked S scope (.quote (.integer value)))
    (integers : P.integers = true) : oldTermWith P c = some (.int value) := by
  obtain ⟨old, enabled, plus⟩ := P
  change enabled = true at integers
  subst integers
  cases c
  rfl

/-- With `plus`, a BINARY-+ call is a body context around its two lowered argument bodies. -/
theorem lowerBodyWith_binaryAdd (members : Signature) {plus : P.old.Symbol 2}
    (hplus : P.plus = some plus) {lhs rhs : Raw}
    (named : Primitive.binaryAdd.name = Primitive.binaryAdd.name)
    (binary : (RawArgs.cons lhs (.cons rhs .nil)).arity = 2) (left : Checked S scope lhs)
    (right : Checked S scope rhs) :
    lowerBodyWith P members (.call (.primitive .binaryAdd named binary) (.cons left (.cons right .nil))) =
      (do
        let l ← lowerBodyWith P members left
        let r ← lowerBodyWith P members right
        return .apply (.app plus (Fin.cases (.var (0 : Fin 2)) (Fin.cases (.var 1) Fin.elim0)))
          (Fin.cases l (Fin.cases r Fin.elim0))) := by
  obtain ⟨old, integers, declared⟩ := P
  change old.Symbol 2 at plus
  change declared = some plus at hplus
  subst hplus
  rfl

end Silmaril.Logic.ACL2.Translated.Recursive
