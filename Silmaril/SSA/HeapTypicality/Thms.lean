module

public import Silmaril.SSA.HeapTypicality.Defs
public import Silmaril.SSA.Krishnaswami.Par.Only.Thms
import Silmaril.Proofs.SSA.HeapTypicality.Rigidity
import Silmaril.Proofs.SSA.HeapTypicality.Transfer

/-! C1 for fixed data, assertions and finite heaps, including recursive real regions. -/

public section

namespace SSA.HeapTypicality

open Ref SSA.Std Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {I : Implementation N}

/-- The specifications alone force agreement wherever the standard machine does not fault. -/
theorem standard_sub (hs : I.Specified) : (mach N).Sub I.machine :=
  Proofs.standard_sub hs

/-- Persistence on all safe inputs also forces faults on missing cells. -/
theorem rigid (hs : I.Specified) (hp : ∀ a, I.machine.PersAct a) : I = standard N :=
  Proofs.rigid hs hp

/-- Any two preconditions and exit types with the same denotations suffice. -/
theorem eqReg_transfer (hs : I.Specified) {Γ : Ctx sig} {l : sig.LTy}
    {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
    {P' : Assn I.model Γ} {L' : LTyR I.model Γ l}
    (hP : P'.sat = P.sat) (hL : L'.post = L.post) {r s : Reg sig Γ l}
    (h : EqReg L (realize (model N) r) (realize (model N) s) P) :
    EqReg L' (realize I.model r) (realize I.model s) P' :=
  Proofs.eqReg_transfer hs hP hL h

/-- All real regions, arbitrary refined exits, every compatible frame.
There is no locality, termination or loop-free premise. -/
theorem typical : (language N).Typical (distinguished N) :=
  Proofs.typical

end SSA.HeapTypicality
