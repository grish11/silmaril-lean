module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Rules
public import Silmaril.SSA.SeparationInstitution.Concurrent.Thms
public import Silmaril.SSA.Krishnaswami.Std.ExampleLock.Thms

/-! # A detached child with two simultaneously live locks -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.SeparationInstitution.Dynamic

open _root_.SSA _root_.SSA.Ref
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

def emptyFormula (n : ℕ) : FmlIn (Std.thr 𝔸) Γ := Std.BodyIn.emp.fml n

def finish (n : WithTop ℕ) : LTyR (Std.thr 𝔸).parts Γ (.arr .unit) :=
  .arr .unit (obsA (Std.thr 𝔸) (.unit :: Γ) n ∅) Fx.one

/-- The two locks have empty invariants. Their fresh names, full
permissions and lifetimes are governed by the native machine. -/
def child : CTm (Std.thr 𝔸) [] (.arr .unit) .reg :=
  .newlock (emptyFormula 𝔸 0) (.newlock (emptyFormula 𝔸 1)
    (.destroy (.var .z) (.destroy (.var (.s .z)) (.app .stoup .unit))))

def program : CTm (Std.thr 𝔸) [] (.arr .unit) .reg :=
  .fork (emptyFormula 𝔸 2) (emptyFormula 𝔸 2) (child 𝔸)
    (.detach (.var .z) (.app .stoup .unit))

def scheduled := run (St.init (Tree.forget ((program 𝔸).den PUnit.unit)))

end Silmaril.SSA.SeparationInstitution.Dynamic
