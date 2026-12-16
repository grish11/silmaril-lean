module

public import Silmaril.SSA.PowersetSyntax.Logic

/-! # Consequences of the equality and existential schemas -/

public section

namespace Silmaril.SSA.PowersetSyntax.Proofs

variable {S : SSA.Sig} {D : Language S} {A : Sequents D} {Δ : List D.Kind} {a : D.Kind}

theorem frame_eq (P F : Form D Δ) (v w : Expr D Δ a) :
    Entails A ((P.star F).meet (.eq v w)) ((P.meet (.eq v w)).star F) := by
  let B : Form D (a :: Δ) := (P.up.meet (.eq v.up (.var .here))).star F.up
  have inst (x : Expr D Δ a) : B.inst x = (P.meet (.eq v x)).star F := by
    change ((P.up.inst x).meet (.eq (v.up.sub (Sub.cons x Expr.var)) x)).star (F.up.inst x) = _
    rw [Form.up_inst, Expr.up_inst, Form.up_inst]
  have h := Entails.replace (A := A) v w B
  rw [inst, inst] at h
  have reflexive : Entails A P (P.meet (.eq v v)) :=
    .meet (.refl P) (.trans (.top P) (.eqRefl v))
  exact .trans (.meet (.right _ _) (.trans (.left _ _) (.star reflexive (.refl F)))) h

theorem ex_join (P Q : Form D (a :: Δ)) : Entails A (P.join Q).ex (P.ex.join Q.ex) :=
  .exLeft (.join (.exRight (.inl _ _)) (.exRight (.inr _ _)))

theorem assoc_rev (P F G : Form D Δ) : Entails A (P.star (F.star G)) ((P.star F).star G) :=
  .trans (.comm _ _) (.trans (.assoc _ _ _) (.trans (.comm _ _)
    (.trans (.assoc _ _ _) (.comm _ _))))

end Silmaril.SSA.PowersetSyntax.Proofs
