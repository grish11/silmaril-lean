module

public import Silmaril.Logic.PwTInstitution.Defs
public import Silmaril.Semantics.PwT.DraftFragment.Defs

/-! # Denotation queries for the finite-domain draft fragment -/

@[expose] public section

namespace Silmaril.Logic.PwTInstitution

open Silmaril.Semantics

/-- Where the draft S3 equation is required. -/
inductive PreScope where
  | carrier
  | total

def PreScope.seq (k : PreScope) (a : PwT.DraftRead) : PwT.Model → PwT.Model → PwT.Model → Prop :=
  match k with
  | .carrier => a.SeqOn
  | .total => a.SeqTotal

/-- Lift the existing relaxed leaf sets along the given tree. Unsupported
constructors have no witnesses. Only the value domain of `a` is used. -/
def draftDenotes (a : PwT.DraftRead) (k : PreScope) (α : PwT.ThreadId) :
    PwT.Stmt → PwT.Model → Prop
  | .read r x .relaxed => a.Reads α r x
  | .write x .relaxed (.val i) => a.Stores α x i
  | .seq l r => PwT.DraftRead.seqSet (k.seq a) (draftDenotes a k α l) (draftDenotes a k α r)
  | _ => fun _ => False

def draftFragment (a : PwT.DraftRead) (k : PreScope) : Semantics :=
  ⟨draftDenotes a k, a.CompleteOn⟩

end Silmaril.Logic.PwTInstitution
