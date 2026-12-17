module

public import Silmaril.Proofs.SSA.RestrictiveExits.ReadOnly.Feedback
public import Silmaril.Proofs.SSA.RestrictiveExits.ReadOnly.Real

/-! Strengthen a partial calculation along concrete operational executions. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
open _root_.SSA.Conservativity.Sequential (embed)
open RestrictiveExits.Proofs.Allocation
variable {p : sig.CTy}

def pre (b : Bool) (B : sig.Ty) (t : LTm sig Γ l p) (γ : (I).env Γ)
    (x : (I).lab (shape p)) : Pre N ((I).lab l) :=
  fun Q => (if b then Terminating.twp else wp) (specs N) B (t.emb T) γ Q x

theorem pull {B : sig.Ty} {b : Bool} (t : LTm sig Γ l p) {w : World N} {γ δ : (I).env Γ}
    (env : w.env Γ γ δ) {x y : (I).lab (shape p)} (a : w.lab (shape p) x y) :
    Pull b (fun u => u.lab l) w (real t γ x) (pre false B t δ y) (pre b B t δ y) := by
  induction t generalizing w with
  | stoup => cases b <;> exact Pull.ret a
  | fst _ ih => cases b <;> exact ih env (x := .inl x) (y := .inl y) a
  | snd _ ih => cases b <;> exact ih env (x := .inr x) (y := .inr y) a
  | top => exact x.elim
  | pair _ _ ih ik =>
    cases x <;> cases y <;> cases b <;> first | exact a.elim | exact ih env a | exact ik env a
  | app _ v ih => cases b <;> exact ih env (World.pure_rel v env)
  | lam _ ih => cases b <;> exact ih (γ := (γ, x)) (δ := (δ, y)) ⟨env, a⟩ (x := ()) (y := ()) trivial
  | let_ v _ ih => cases b <;> exact ih ⟨env, World.pure_rel v env⟩ a
  | letpair v _ ih =>
    have r := World.pure_rel v env
    cases b <;> exact ih (γ := ((γ, ((I).val v γ).1), ((I).val v γ).2))
      (δ := ((δ, ((I).val v δ).1), ((I).val v δ).2)) ⟨⟨env, r.1⟩, r.2⟩ a
  | case v _ _ ih ik =>
    have r := World.pure_rel v env
    unfold pre
    cases b <;> simp only [real, embed, RTm.den, Bool.false_eq_true, ↓reduceIte, LTm.emb, wp, Terminating.twp]
    all_goals cases e : (I).val v γ <;> cases f : (I).val v δ <;>
      rw [e, f] at r
    all_goals first
      | exact r.elim
      | rename_i v₁ v₂; exact ih (γ := (γ, v₁)) (δ := (δ, v₂)) ⟨env, r⟩ a
      | rename_i v₁ v₂; exact ik (γ := (γ, v₁)) (δ := (δ, v₂)) ⟨env, r⟩ a
  | abort v => exact ((I).val v γ).elim
  | op f v r ih =>
    have h := Pull.act (b := b) B f (World.pure_rel v env)
    have hd := (embed I (.lam r)).funSupports_den γ
    have k := h.bind hd (q := fun z => pre false B r (δ, z) ()) (v := fun z => pre b B r (δ, z) ())
      (fun u x y e l => ih (γ := (γ, x)) (δ := (δ, y)) ⟨World.env_mono e env, l⟩ (x := ()) (y := ()) trivial)
    cases b <;> exact k
  | @slet _ _ _ p t r ih ik =>
    have k := Pull.bind (ik env a) ((embed I t).funSupports_den γ)
      (q := pre false B t δ) (v := pre b B t δ) (fun _ _ _ e l => ih (World.env_mono e env) l)
    cases b <;> cases p <;> exact k
  | fix s t ih ik =>
    have j := Pull.feedback ((embed I t).funSupports_den γ) (p := pre false B t δ) (t := pre b B t δ)
      a (fun _ _ _ e l => ik (World.env_mono e env) l)
    have k := j.bind ((embed I s).funSupports_den γ)
      (q := pre false B s δ) (v := pre b B s δ) (fun _ _ _ e l => ih (World.env_mono e env) l)
    cases b <;> exact k

end Silmaril.SSA.RestrictiveExits.ReadOnly.Arguments
