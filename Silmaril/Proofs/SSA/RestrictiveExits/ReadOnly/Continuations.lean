module

public import Silmaril.SSA.RestrictiveExits.ReadOnly.Defs
public import Silmaril.SSA.RestrictiveExits.Allocating

/-! A read-only computation with unreachable exits absorbs every continuation. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)

variable {b : Bool} {L : LTyR (thr N).parts Γ l}

theorem noExit_at (l : sig.LTy) (γ : (model N).env Γ) :
    (noExit (N := N) l).at γ = fun _ => ∅ := by
  induction l <;> funext x
  case top => exact x.elim
  case arr => rfl
  case prod l k i j => cases x <;> first | exact congrFun i _ | exact congrFun j _

private theorem fixed (l : sig.LTy) : (noExit (N := N) (Γ := Γ) l).set .none = noExit l := by
  induction l <;> simp [noExit, LTyR.set, *]

theorem unreachable (t : Lbl sig Γ l k) : D (.lab .part L (t.emb T) (noExit k)) := by
  rw [← fixed (N := N) (Γ := Γ) k]
  apply type_lab (B := .unit)
  intro γ
  change (noExit (N := N) k).at γ ≤ _
  rw [noExit_at]
  exact fun _ => Set.empty_subset _

theorem empty_eq (t u : CTm T Γ l (.lab k))
    (dt : D (.lab .part L t (noExit k))) (du : D (.lab .part L u (noExit k))) :
    D (.eqLab b L t u (noExit k)) := by
  induction k with
  | top => exact .transLab (.topEta dt (.top .part)) (.symmLab (.topEta du (.top .part)))
  | prod k m ih ik =>
    have h := CDer.andEta (b := b) (.pair .part (.fst .part dt) (.snd .part dt)) dt
    have j := CDer.andEta (b := b) (.pair .part (.fst .part du) (.snd .part du)) du
    exact .transLab (.symmLab h) (.transLab (.congPair (ih _ _ (.fst .part dt) (.fst .part du))
      (ik _ _ (.snd .part dt) (.snd .part du))) j)
  | arr A =>
    have mk (v : CTm T Γ l (.lab (.arr A))) :
        D (.lab .part L (.lam (.app v.wk (.var .z))) (.arr A .bot .none)) :=
      CDer.lam (𝓔 := eff N) (ε := Fx.none) .part (.subEffectReg .part (.bot .part) (Fx.le_none _))
    exact .transLab (.symmLab (.arrEta (mk t) dt))
      (.transLab (.congLam .none .eqBot) (.arrEta (mk u) du))

theorem sub_noExit (L : LTyR (thr N).parts Γ l) : SubD L (noExit l) := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ g => g.elim) (Fx.le_none _)
  | prod _ _ i j => exact .prod i j

/-- Route any returned value to a dummy unit exit; the precise output
postcondition is irrelevant to the read-only typing. -/
def forgetValue : (l : sig.LTy) → Lbl sig Γ (.arr .unit) l
  | .top => .top
  | .prod l k => .pair (forgetValue l) (forgetValue k)
  | .arr _ => .lam (.app .stoup .unit)

theorem forgetValue_type (L : LTyR (thr N).parts Γ l) :
    D (.lab .part (.arr .unit .top .one) ((forgetValue l).emb T) L) := by
  induction L with
  | top => exact .top .part
  | prod _ _ i j => exact .pair .part i j
  | arr A Q φ =>
    exact .lam .part (.conseq .part (.app .part (.stoup .part) .unit (Fx.one_le φ))
      (fun _ _ _ => trivial))

variable {r : Reg sig Γ l} {P : CAssn (thr N) Γ} {ε : Fx}

theorem absorb (d : D (.reg .part (noExit l) (r.emb T) P ε))
    (t : Lbl sig Γ l (.arr .unit)) :
    D (.eqReg b L ((LTm.slet t (.slet (forgetValue l) r)).emb T) (r.emb T) P) := by
  have i : D (.lab .part L .stoup (noExit l)) := unreachable .stoup
  have h := CDer.sletReg .part i d
  have e : (r.emb T).ssubst .stoup = r.emb T := by
    exact (LTm.emb_ssubst r .stoup).symm.trans (congrArg (LTm.emb T) r.ssubst_stoup)
  have w : D (.reg .part L (r.emb T) P ε) := .narrowReg .part d (sub_noExit L)
  have unit := e ▸ CDer.stoupBetaReg (b := b) h (e.symm ▸ w)
  let f := forgetValue (Γ := Γ) l
  have m : D (.lab .part L ((f.emb T).ssubst (t.emb T)) (noExit l)) := by
    rw [← LTm.emb_ssubst]
    exact unreachable _
  have first := CDer.sletReg .part (unreachable (L := L) t)
    (.sletReg .part (unreachable f) d)
  exact .transReg (.stoupBetaReg first (.sletReg .part m d))
    (.transReg (.congSletReg (empty_eq _ _ m i) (.reflReg d)) unit)

end Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
