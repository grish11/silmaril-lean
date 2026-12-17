module

public import Silmaril.Proofs.SSA.RestrictiveExits.ReadOnly.Continuations

/-! Commutation of two adapted regions with no reachable exit. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)

variable {b : Bool} {L U V : LTyR (thr N).parts Γ l} {r s : Reg sig Γ l}
  {P : CAssn (thr N) Γ} {α β ε δ : Fx}

private def adapted (r : Reg sig Γ l) : Reg sig Γ (.arr .unit) :=
  .slet (forgetValue l) r

private def suffix (s : Reg sig Γ l) (t : Reg sig (.unit :: .unit :: Γ) l) :
    Lbl sig Γ l (.arr .unit) :=
  .lam (.slet (.lam t) (adapted s).wk)

private theorem compound (d : D (.reg .part (noExit l) (r.emb T) P ε))
    (s : Reg sig Γ l) (t : Reg sig (.unit :: .unit :: Γ) l) :
    D (.reg .part L ((LTm.slet (suffix s t) (adapted r)).emb T) P ε) :=
  .sletReg .part (unreachable _) (.sletReg .part (unreachable _) d)

theorem nonreturning
    (hr : D (.reg .part U (r.emb T) P α)) (ro : α.ro)
    (hs : D (.reg .part V (s.emb T) P β)) (so : β.ro)
    (d : D (.reg .part (noExit l) (r.emb T) P ε))
    (e : D (.reg .part (noExit l) (s.emb T) P δ)) :
    D (.eqReg b L (r.emb T) (s.emb T) P) := by
  let t : Reg sig (.unit :: .unit :: Γ) l := r.wk.wk
  have c : CLaw (eff N) (ax N) (CDer (specs N) (eff N) (ax N)) b L
      ((LTm.slet (suffix s t) (adapted r)).emb T)
      ((LTm.slet (suffix r (t.ren Ren.swap)) (adapted s)).emb T) P := by
    simp only [suffix, LTm.emb, LTm.wk, LTm.emb_ren]
    exact .commuteRo (t.emb T) (.sletReg .part (forgetValue_type U) hr) ro
      (.sletReg .part (forgetValue_type V) hs) so
  exact .transReg (.symmReg (absorb d (suffix s t)))
    (.transReg (.law' c (compound d _ _) (compound e _ _)) (absorb e (suffix r _)))

end Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
