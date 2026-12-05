module

public import Silmaril.Logic.ACL2.Translated.Recursive.Defs

@[expose] public section

/-!
Recursive bodies with a BINARY-+ context.

`Translated.Recursive.lowerBody` lowers a checked body into `ACL2.Recursive.Body` over the empty
old signature. Its only application context is CONS, and it has no integer literals, so a
proper-list count `(binary-+ '1 (f (cdr x)))` does not lower. The recursive IR itself already
allows any pure context: `Body.apply` takes an old-signature term with holes for its argument
bodies, and the termination certificate checks every argument body on the current branch path.

This module lowers over `oldSignature`, which declares only BINARY-+ (arity two). It adds two cases
to the existing lowering:

* a quoted integer is the core term `.int`;
* a BINARY-+ call is the pure context `.app plus [□, □]` around its two lowered argument bodies,
  in the same way as CONS.

Everything else is lowered as `Translated.Recursive.lowerBody` lowers it. Recursive calls stay
calls of block members whose arguments are old terms, so a recursive call nested in another
recursive call's argument does not lower. A model of `oldSignature` must interpret `plus`;
`plusLaw` states the intended ACL2 meaning.
-/

namespace Silmaril.Logic.ACL2.Translated.RecursiveArith

open Translated.Recursive (conspName cdrName carName eqName endpName)

/-- The old signature of the lowered bodies: BINARY-+ only. -/
def oldSignature : Signature := Signature.empty.add Primitive.binaryAdd.name 2

def plus : oldSignature.Symbol 2 := ⟨Primitive.binaryAdd.name, rfl⟩

variable {S : Signature} {scope : List Name}

/-- Old terms: `Translated.Recursive.oldTerm`'s cases, quoted integers, and BINARY-+. -/
def oldTerm : {raw : Raw} → Checked S scope raw → Option (Term oldSignature scope.length)
  | _, .var slot _ => some (.var slot)
  | _, .quote (literal := .symbol name) _ _ =>
      if name = Standard.Symbol.nil.toName then some .nil else none
  | _, .quote (literal := .integer value) _ _ => some (.int value)
  | _, .ite test yes no => do
      return .ite (← oldTerm test) (← oldTerm yes) (← oldTerm no)
  | _, .call (.primitive .binaryAdd _ _) (.cons lhs (.cons rhs .nil)) => do
      let left ← oldTerm lhs
      let right ← oldTerm rhs
      return .app plus (Fin.cases left (Fin.cases right Fin.elim0))
  | _, .call (name := name) _ (.cons arg .nil) => do
      let t ← oldTerm arg
      if name = conspName then some (.consp t)
      else if name = cdrName then some (.cdr t)
      else if name = carName then some (.car t)
      else none
  | _, .call (name := name) _ (.cons lhs (.cons rhs .nil)) => do
      if name = eqName ∨ name = Primitive.equal.name then
        return .equal (← oldTerm lhs) (← oldTerm rhs)
      else none
  | _, _ => none

def oldArgs : {args : RawArgs} → CheckedArgs S scope args →
    Option (Fin args.arity → Term oldSignature scope.length)
  | _, .nil => some Fin.elim0
  | _, .cons head tail => do
      return Fin.cases (← oldTerm head) (← oldArgs tail)

/-- `Translated.Recursive.lowerBody` with a BINARY-+ context. A caller using ENDP must establish
its logical complement law for CONSP, as for `Translated.Recursive.lowerBody`. -/
def lowerBody (members : Signature) :
    {raw : Raw} → Checked S scope raw → Option (Recursive.Body oldSignature members scope.length)
  | _, .ite (.call (name := name) callee (.cons arg .nil)) yes no => do
      if name = endpName then
        return .ite (.consp (← oldTerm arg)) (← lowerBody members no) (← lowerBody members yes)
      else
        return .ite (← oldTerm (.call callee (.cons arg .nil)))
          (← lowerBody members yes) (← lowerBody members no)
  | _, .ite test yes no => do
      return .ite (← oldTerm test) (← lowerBody members yes) (← lowerBody members no)
  | _, .call (.primitive .cons _ _) (.cons head (.cons tail .nil)) => do
      let left ← lowerBody members head
      let right ← lowerBody members tail
      return .apply (.cons (.var (0 : Fin 2)) (.var 1)) (Fin.cases left (Fin.cases right Fin.elim0))
  | _, .call (.primitive .binaryAdd _ _) (.cons lhs (.cons rhs .nil)) => do
      let left ← lowerBody members lhs
      let right ← lowerBody members rhs
      return .apply (.app plus (Fin.cases (.var (0 : Fin 2)) (Fin.cases (.var 1) Fin.elim0)))
        (Fin.cases left (Fin.cases right Fin.elim0))
  | _, .call (name := name) (actuals := actuals) (.external declared) args =>
      match members.resolve name actuals.arity with
      | some f => Recursive.Body.call f <$> oldArgs args
      | none => Recursive.Body.base <$> oldTerm (.call (.external declared) args)
  | _, term => Recursive.Body.base <$> oldTerm term

/-- The intended meaning of `plus` in an old model over ACL2 objects: ACL2's BINARY-+. -/
def plusLaw (M : Model oldSignature) (binaryAdd : M.primitives.Value → M.primitives.Value →
    M.primitives.Value) : Prop :=
  ∀ args : Fin 2 → M.primitives.Value, M.interpret plus args = binaryAdd (args 0) (args 1)

end Silmaril.Logic.ACL2.Translated.RecursiveArith
