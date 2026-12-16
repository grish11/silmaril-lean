module

public import Silmaril.SSA.Conservativity.Defs
import Silmaril.Proofs.SSA.Conservativity.Typing
import Silmaril.Proofs.SSA.Conservativity.Annotated

public section

namespace SSA.Conservativity.Proofs

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

private theorem typed (h : FreePre Sg) (u : LTm S Γ l p) :
    Typed Sg 𝓔 Ax (plain T Γ l) u (result T Γ p) := by
  cases p with
  | reg => exact type_reg h u .top
  | lab _ => exact type_lab h u

-- Make a slot for the scrutinee beneath one or two bound variables.
private theorem slot {A B C : S.Ty} (v : Tm S .pure Γ C) (r : Reg S (B :: A :: Γ) l) :
    (r.ren Ren.wk.lift.lift).subst ((Subst.id Γ).cons v).lift.lift = r := by
  rw [LTm.subst_ren, ← Subst.lift_renL, ← Subst.lift_renL, Subst.renL_wk_cons,
    Subst.lift_id, Subst.lift_id, LTm.subst_id]

private theorem changeValue (h : FreePre Sg) {A : S.Ty} {v w : Tm S .pure Γ A}
    (hv : VEqv v w) (c : Reg S (A :: Γ) l) {r s : Reg S Γ l}
    (er : c.subst₁ v = r) (es : c.subst₁ w = s) :
    Annotated Sg 𝓔 Ax (plain T Γ l) r s .top := by
  subst r
  subst s
  exact .value c hv (type_reg h _ .top) (type_reg h _ .top)

private theorem axiomStep (h : FreePre Sg) {u v : LTm S Γ l p} (a : LAx u v) :
    Annotated Sg 𝓔 Ax (plain T Γ l) u v (result T Γ p) :=
  .ax a (typed h u) (typed h v)

theorem conway_annotated (h : FreePre Sg) {u v : LTm S Γ l p} (a : Conway u v) :
    Annotated Sg 𝓔 Ax (plain T Γ l) u v (result T Γ p) := by
  induction a with
  | refl _ u => exact .refl (typed h u)
  | symm _ _ ih => exact .symm ih
  | trans _ _ _ ih ik => exact .trans ih ik
  | fst_congr _ _ ih => exact .fst ih
  | snd_congr _ _ ih => exact .snd ih
  | pair_congr _ _ _ ih ik => exact .pair ih ik
  | fix_congr _ _ _ ih ik => exact .fix ih ik
  | slet_congr _ _ _ ih ik => exact .slet ih ik
  | lam_congr _ _ ih =>
    rw [← plain_wk] at ih
    exact .lam Fx.none ih
  | @app_congr _ Γ l A t t' v w _ hv ih =>
    refine .trans (.app v ih) (changeValue h hv (.app t'.wk (.var .z)) ?_ ?_)
    all_goals simp only [LTm.subst, LTm.subst₁_wk, Tm.subst, Tm.up_pure]; rfl
  | @let_congr _ Γ l A v w r s hv _ ih =>
    rw [← plain_wk] at ih
    refine .trans (.let_ v (.conseq ih fun _ _ _ => trivial))
      (changeValue h hv (.let_ (.var .z) s.wk₁) ?_ ?_)
    all_goals simp only [LTm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id,
      LTm.subst_id, Tm.subst, Tm.up_pure]; rfl
  | @op_congr _ Γ l f v w r s hv _ ih =>
    obtain ⟨e, he⟩ := h f v
    rw [← plain_wk] at ih
    refine .trans (.conseq (.op v e .top (.conseq ih fun _ _ _ => trivial)) (frame_pre he .top))
      (changeValue h hv (.op f (.var .z) s.wk₁) ?_ ?_)
    all_goals simp only [LTm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id,
      LTm.subst_id, Tm.subst, Tm.up_pure]; rfl
  | @letpair_congr _ Γ l A B v w r s hv _ ih =>
    rw [← plain_wk, ← plain_wk] at ih
    refine .trans (.letpair v (.conseq ih fun _ _ _ => trivial))
      (changeValue h hv (.letpair (.var .z) (s.ren Ren.wk.lift.lift)) ?_ ?_)
    all_goals simp only [LTm.subst, slot, Tm.subst, Tm.up_pure]; rfl
  | @case_congr _ Γ l A B v w r s t u hv _ _ ih ik =>
    rw [← plain_wk] at ih ik
    refine .trans (.case v (.conseq ih fun _ _ _ => trivial) (.conseq ik fun _ _ _ => trivial))
      (changeValue h hv (.case (.var .z) s.wk₁ u.wk₁) ?_ ?_)
    all_goals simp only [LTm.subst, LTm.wk₁_subst_lift_cons, Subst.lift_id,
      LTm.subst_id, Tm.subst, Tm.up_pure]; rfl
  | abort_congr _ hv =>
    refine changeValue h hv (.abort (.var .z)) ?_ ?_
    all_goals simp only [LTm.subst, Tm.subst, Tm.up_pure]; rfl
  | fix_unif no => exact (no rfl).elim
  | _ => apply axiomStep h; rule_by_tag SSA.LAx

theorem conway_cder (h : FreePre Sg) {u v : LTm S Γ l p} (a : Conway u v) :
    CEq Sg 𝓔 Ax b (plainEq T u v) := by
  have he := annotated_cder (b := b) (conway_annotated (𝓔 := 𝓔) (Ax := Ax) h a)
  cases p <;> exact he

end SSA.Conservativity.Proofs
