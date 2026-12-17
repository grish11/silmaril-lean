module

public import Silmaril.SSA.RestrictiveExits.Terminating.Defs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! Partial S8 at read-only entries. New work on Neel Krishnaswami’s
*ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA` and `notes/concurrent/theorems.md` §6.1. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.ReadOnly
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- Keep the exit shape. Every input assertion is false and carries no
effect promise. A partial typing here need not have an empty precondition. -/
def noExit : (l : sig.LTy) → LTyR (thr N).parts Γ l
  | .top => .top
  | .prod l k => .prod (noExit l) (noExit k)
  | .arr A => .arr A .bot .none

end Silmaril.SSA.RestrictiveExits.ReadOnly
