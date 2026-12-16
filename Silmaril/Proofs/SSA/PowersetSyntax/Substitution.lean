module

public import Silmaril.SSA.PowersetSyntax.Defs

/-! # Substitution through logical terms and quantifiers -/

public section

namespace Silmaril.SSA.PowersetSyntax.Proofs

variable {S : SSA.Sig} {D : Language S} {Δ Ξ Ω : List D.Kind} {a b : D.Kind}

theorem expr_id (u : Expr D Δ a) : u.sub Expr.var = u := by
  induction u with
  | var => rfl
  | value v arg ih => simp [Expr.sub, ih]
  | call f arg ih => simp [Expr.sub, ih]

theorem expr_comp (u : Expr D Δ a) (σ : Sub D Δ Ξ) (τ : Sub D Ξ Ω) :
    (u.sub σ).sub τ = u.sub (fun x => (σ x).sub τ) := by
  induction u with
  | var => rfl
  | value v arg ih => simp [Expr.sub, ih]
  | call f arg ih => simp [Expr.sub, ih]

private theorem lift_id : @Sub.lift _ D Δ Δ a Expr.var = @Expr.var _ D (a :: Δ) := by
  funext k x
  cases x <;> rfl

theorem form_id (U : Form D Δ) : U.sub Expr.var = U := by
  induction U <;> simp [Form.sub, expr_id, lift_id, *]

private theorem lift_comp (σ : Sub D Δ Ξ) (τ : Sub D Ξ Ω) :
    (fun {k} (x : Slot (a :: Δ) k) => (σ.lift x).sub τ.lift) =
      @Sub.lift _ D Δ Ω a (fun x => (σ x).sub τ) := by
  funext k x
  cases x with
  | here => rfl
  | next x =>
    change ((σ x).sub (Rename.sub Slot.next)).sub τ.lift =
      ((σ x).sub τ).sub (Rename.sub Slot.next)
    rw [expr_comp, expr_comp]
    rfl

theorem form_comp (U : Form D Δ) (σ : Sub D Δ Ξ) (τ : Sub D Ξ Ω) :
    (U.sub σ).sub τ = U.sub (fun x => (σ x).sub τ) := by
  induction U generalizing Ξ Ω <;> simp [Form.sub, expr_comp, lift_comp, *]

theorem up_inst (U : Form D Δ) (e : Expr D Δ a) : U.up.inst e = U := by
  unfold Form.inst Form.up Form.ren
  rw [form_comp]
  exact form_id U

theorem expr_up_inst (u : Expr D Δ a) (e : Expr D Δ b) : u.up.sub (Sub.cons e Expr.var) = u := by
  unfold Expr.up
  rw [expr_comp]
  exact expr_id u

theorem up_lift (U : Form D Δ) (ρ : Rename Δ Ξ) :
    (U.up (a := a)).ren ρ.lift = (U.ren ρ).up := by
  unfold Form.up Form.ren
  rw [form_comp, form_comp]
  rfl

theorem up_swap (U : Form D Δ) : ((U.up (a := b)).up (a := a)).ren Rename.swap = U.up.up := by
  unfold Form.up Form.ren
  rw [form_comp, form_comp, form_comp]
  rfl

end Silmaril.SSA.PowersetSyntax.Proofs
