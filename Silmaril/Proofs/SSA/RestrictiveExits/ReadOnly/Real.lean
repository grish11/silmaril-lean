module

public import Silmaril.Proofs.SSA.RestrictiveExits.ReadOnly.Simulation
public import Silmaril.Proofs.SSA.RestrictiveExits.Returns

/-! The threaded embedding of real code stays in the first segment. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
open _root_.SSA.Conservativity.Sequential (embed)
open RestrictiveExits.Proofs (tree)
open RestrictiveExits.Proofs.Allocation
variable {p : sig.CTy}
local notation "M" => Model.Mt (model N)

def real : {p : sig.CTy} → LTm sig Γ l p → (I).env Γ → (I).lab (shape p) → (I).T ((I).lab l)
  | .reg, r, γ, _ => (embed I r).den γ
  | .lab _, t, γ, x => (embed I t).den γ x

theorem threaded (t : LTm sig Γ l p) (γ : (I).env Γ) (x : (I).lab (shape p)) :
    tree (t.emb T) γ x = Tree.thrF (real t γ x) := by
  induction t with
  | stoup => exact (Tree.thrF_ret _).symm
  | fst _ ih => exact ih γ (.inl x)
  | snd _ ih => exact ih γ (.inr x)
  | top => exact x.elim
  | pair _ _ ih ik => cases x <;> first | exact ih γ _ | exact ik γ _
  | lam _ ih => exact ih (γ, x) ()
  | app _ _ ih => exact ih γ _
  | let_ _ _ ih | letpair _ _ ih => exact ih _ x
  | case v _ _ ih ik =>
    simp only [tree, LTm.emb, CTm.den, real, embed, RTm.den]
    cases (I).val v γ <;> first | exact ih _ () | exact ik _ ()
  | abort v => exact ((I).val v γ).elim
  | op _ _ _ ih =>
    simp only [tree, LTm.emb, CTm.den, real, embed, RTm.den, Tree.thrF_bind]
    exact congrArg _ (funext fun a => ih (γ, a) ())
  | @slet _ _ _ p t u ih ik =>
    cases p <;> simp only [tree, LTm.emb, CTm.den, real, embed, RTm.den, Tree.thrF_bind]
    all_goals exact congrArg₂ Tree.bind (ik γ x) (funext (ih γ))
  | fix _ _ ih ik =>
    simp only [tree, LTm.emb, CTm.den, real, embed, RTm.den, Tree.thrF_bind, Tree.thrF_dagger]
    exact congrArg₂ Tree.bind (congrArg (fun z => Tree.dagger z x) (funext (ik γ))) (funext (ih γ))

theorem Pull.act {b : Bool} {w : World N} (B : sig.Ty) (f : SEOp)
    {x y : (I).ty (sig.esrc f)} (e : w.ty (sig.esrc f) x y) :
    Pull b (fun s => s.ty (sig.etrg f)) w ((I).act f x)
      (action (specs N) B f y) (action (specs N) B f y) := by
  rintro h g cells ready F Q R m ⟨a, z, q, d, par, res, j⟩
  refine ⟨a, z, q, d, par, ?_, j⟩
  intro v ok q' post g' j'
  have safe : (I).mach.step ⟨f, x⟩ h ≠ none := by
    have i := ready.1
    erw [Model.act, actT, Machine.faults_op_iff] at i
    unfold Model.Mt Machine.withGhostT at i
    rwa [Machine.only_step_of trivial] at i
  obtain ⟨u, C, x', h', e, st, av, rel, cells'⟩ :=
    match_step f (F ∪ supp (⟨.inl f, x⟩ : (I).sig.Act)) cells e safe par.1 post.1 j.1.1 j'.1.1
  obtain ⟨i, k⟩ := Finset.disjoint_union_right.mp av
  refine m v ⟨res v ok q' post g' j', u, C, x', h', e, rel, cells', ?_, i⟩
  erw [Model.act, actT, Machine.exits_op_iff]
  unfold Model.Mt Machine.withGhostT
  rw [Machine.only_step_of trivial]
  obtain ⟨O, l, p, sub, fresh⟩ := st
  exact ⟨O, l, p, sub, k, fresh⟩

end Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
