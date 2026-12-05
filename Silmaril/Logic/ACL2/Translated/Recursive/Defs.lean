module

public import Silmaril.Logic.ACL2.Recursive.Defs
public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.Recursive

def conspName : Name := ⟨"COMMON-LISP", "CONSP"⟩
def cdrName : Name := ⟨"COMMON-LISP", "CDR"⟩
def carName : Name := ⟨"COMMON-LISP", "CAR"⟩
def eqName : Name := ⟨"COMMON-LISP", "EQ"⟩
def endpName : Name := ⟨"COMMON-LISP", "ENDP"⟩

/-- What a lowering may produce beyond the pure CDR-recursive profile. `old` is the signature of
the lowered old terms. With `integers`, a quoted integer is the core term `.int`. With `plus`, a
BINARY-+ call is an old term `.app plus`, and in a body a context around its two argument bodies.
A model of `old` gives `plus` its meaning; nothing here fixes it. -/
structure Profile where
  old : Signature
  integers : Bool
  plus : Option (old.Symbol 2)

/-- The pure CDR-recursive profile: no old symbols, no integers, no BINARY-+. -/
def listProfile : Profile := ⟨Signature.empty, false, none⟩

variable {S : Signature} {scope : List Name} (P : Profile)

/-- Project the old terms of a profile. Cases are tried in order. A caller using EQ must establish
that its logical definition applies EQUAL to the same two arguments. -/
def oldTermWith : {raw : Raw} → Checked S scope raw → Option (Term P.old scope.length)
  | _, .var slot _ => some (.var slot)
  | _, .quote (literal := .symbol name) _ _ =>
      if name = Standard.Symbol.nil.toName then some .nil else none
  | _, .quote (literal := .integer value) _ _ => if P.integers then some (.int value) else none
  | _, .ite test yes no => do
      return .ite (← oldTermWith test) (← oldTermWith yes) (← oldTermWith no)
  | _, .call (.primitive .binaryAdd _ _) (.cons lhs (.cons rhs .nil)) =>
      match P.plus with
      | some plus => do
          let left ← oldTermWith lhs
          let right ← oldTermWith rhs
          return .app plus (Fin.cases left (Fin.cases right Fin.elim0))
      | none => none
  | _, .call (name := name) _ (.cons arg .nil) => do
      let t ← oldTermWith arg
      if name = conspName then some (.consp t)
      else if name = cdrName then some (.cdr t)
      else if name = carName then some (.car t)
      else none
  | _, .call (name := name) _ (.cons lhs (.cons rhs .nil)) => do
      if name = eqName ∨ name = Primitive.equal.name then
        return .equal (← oldTermWith lhs) (← oldTermWith rhs)
      else none
  | _, _ => none

def oldArgsWith : {args : RawArgs} → CheckedArgs S scope args →
    Option (Fin args.arity → Term P.old scope.length)
  | _, .nil => some Fin.elim0
  | _, .cons head tail => do
      return Fin.cases (← oldTermWith P head) (← oldArgsWith tail)

/-- Lower the checked term structurally. Calls to new symbols are separated from the
old terms in the tests and actuals. The member table resolves a call at its original arity.
A caller using ENDP must establish its logical complement law for CONSP. This lets the
CDR certificate check the actual recursive branch under a positive CONSP test. CONS, and BINARY-+
when the profile has `plus`, are contexts around their lowered argument bodies; this case comes
before the old-term fallback, so such a call is a context even when both arguments are old terms. -/
def lowerBodyWith (members : Signature) :
    {raw : Raw} → Checked S scope raw → Option (ACL2.Recursive.Body P.old members scope.length)
  | _, .ite (.call (name := name) callee (.cons arg .nil)) yes no => do
      if name = endpName then
        return .ite (.consp (← oldTermWith P arg)) (← lowerBodyWith members no)
          (← lowerBodyWith members yes)
      else
        return .ite (← oldTermWith P (.call callee (.cons arg .nil)))
          (← lowerBodyWith members yes) (← lowerBodyWith members no)
  | _, .ite test yes no => do
      return .ite (← oldTermWith P test) (← lowerBodyWith members yes) (← lowerBodyWith members no)
  | _, .call (.primitive .cons _ _) (.cons head (.cons tail .nil)) => do
      let left ← lowerBodyWith members head
      let right ← lowerBodyWith members tail
      return .apply (.cons (.var (0 : Fin 2)) (.var 1))
        (Fin.cases left (Fin.cases right Fin.elim0))
  | _, .call (.primitive .binaryAdd binary twoArgs) (.cons lhs (.cons rhs .nil)) =>
      match P.plus with
      | some plus => do
          let left ← lowerBodyWith members lhs
          let right ← lowerBodyWith members rhs
          return .apply (.app plus (Fin.cases (.var (0 : Fin 2)) (Fin.cases (.var 1) Fin.elim0)))
            (Fin.cases left (Fin.cases right Fin.elim0))
      | none => ACL2.Recursive.Body.base <$>
          oldTermWith P (.call (.primitive .binaryAdd binary twoArgs) (.cons lhs (.cons rhs .nil)))
  | _, .call (name := name) (actuals := actuals) (.external declared) args =>
      match members.resolve name actuals.arity with
      | some f => ACL2.Recursive.Body.call f <$> oldArgsWith P args
      | none => ACL2.Recursive.Body.base <$> oldTermWith P (.call (.external declared) args)
  | _, term => ACL2.Recursive.Body.base <$> oldTermWith P term

/-! The pure CDR-recursive profile, under its original names. -/

/-- Project the old terms of the pure CDR-recursive profile. -/
abbrev oldTerm {raw : Raw} (c : Checked S scope raw) : Option (Term Signature.empty scope.length) :=
  oldTermWith listProfile c

abbrev oldArgs {args : RawArgs} (c : CheckedArgs S scope args) :
    Option (Fin args.arity → Term Signature.empty scope.length) :=
  oldArgsWith listProfile c

/-- Lower a body of the pure CDR-recursive profile: no integers and no BINARY-+. -/
abbrev lowerBody (members : Signature) {raw : Raw} (c : Checked S scope raw) :
    Option (ACL2.Recursive.Body Signature.empty members scope.length) :=
  lowerBodyWith listProfile members c

end Silmaril.Logic.ACL2.Translated.Recursive
