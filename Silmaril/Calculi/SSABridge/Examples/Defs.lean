module

public import Silmaril.Calculi.SSABridge.Defs

/-! # Examples in Neel Krishnaswami's intrinsic syntax -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Examples

variable {S : SSA.Sig}

/-- Enter with a left flag. Feed back a right flag once, then return the
captured argument from underneath the loop and case binders. -/
def oneRetry (A : S.Ty) : SSA.Tm S .imp [A] A :=
  .iter (.inl (B := .unit) .unit)
    (.case (.var .z) (.inr (.inr .unit)) (.inl (.var (.s (.s .z)))))

/-- Read the old variable and the first component under a pair binder. -/
def capture (A B C : S.Ty) : SSA.Tm S .pure [A, .prod B C] (.prod A B) :=
  .letpair (.var (.s .z)) (.pair (.var (.s (.s .z))) (.var (.s .z)))

/-- The unused summand annotates an intermediate type only. -/
def discardTag (A : S.Ty) : SSA.Tm S .imp [] .unit :=
  .let_ (.inl (B := A) .unit) .unit

end Silmaril.Calculi.SSABridge.Examples
