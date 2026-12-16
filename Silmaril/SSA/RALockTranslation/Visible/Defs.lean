module

public import Silmaril.SSA.RALockTranslation.Dispatch.Thms
public import Silmaril.SSA.SeparationComparison.History.Thms

/-! Per-location currency in Neel Krishnaswami's well-formed RA machine,
parallel §§9.4(a,d,e). See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine SeparationComparison.History

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {w z : WStore A V} {l ρ x n : A} {U T : View A} {H : Hist A V} {v b : V} {B : Finset A}

/-- The view at l sees the last payload at x. Unrelated histories may be stale. -/
def Visible (w : WStore A V) (l x : A) (H : Hist A V) (v : V) : Prop :=
  ∃ U Vm, w.val.val l = some (.view U) ∧ w.val.val x = some (.hist H) ∧
    H.Last (U.ts x) ∧ H.msg (U.ts x) = some (v, Vm)

end SSA.RALockTranslation
