module

public import Silmaril.SSA.ExpressionReflection.Observation.Defs
import Silmaril.Proofs.SSA.ExpressionReflection.Observation

/-! Test pure values with arbitrary continuations at the original bound. -/

public section

namespace SSA.ExpressionReflection

open LexEquations Tm Observer

variable {S : Sig} {Γ Δ Θ : Ctx S} {A B C D : S.Ty} {F : Fragment}
  {O : Observer F Γ C} {P : Observer F Δ C} {Q : Observer F Θ C}
  {v w : Tm S .pure Γ A}

theorem agrees_eq (e : ExprEq F v.up w.up) : O.Agrees v w :=
  Proofs.agrees_eq e

theorem agrees_map (h : O.Agrees v w) (g : Tm S .pure (A :: Γ) B) :
    O.Agrees (g.subst₁ v) (g.subst₁ w) :=
  Proofs.agrees_map h g

theorem extends_comp {ρ : Ren Γ Δ} {π : Ren Δ Θ} (h : P.Extends O ρ) (k : Q.Extends P π) :
    Q.Extends O (ρ.comp π) :=
  Proofs.extends_comp h k

theorem extends_after (O : Observer F Γ C) (a : Tm S .imp Γ B) (ha : F.fits a) :
    (O.after a ha).Extends O Ren.wk :=
  Proofs.extends_after O a ha

theorem extends_left (O : Observer F Γ C) (a : Tm S .pure Γ (.sum A B))
    (l : Tm S .imp (B :: Γ) C) (hl : F.fits l) : (O.left a l hl).Extends O Ren.wk :=
  Proofs.extends_left O a l hl

theorem extends_right (O : Observer F Γ C) (a : Tm S .pure Γ (.sum A B))
    (k : Tm S .imp (A :: Γ) C) (hk : F.fits k) : (O.right a k hk).Extends O Ren.wk :=
  Proofs.extends_right O a k hk

theorem after_agrees (O : Observer F Γ C) (v : Tm S .pure Γ A) :
    (O.after v.up (F.fits_up v)).Agrees v.wk (.var .z) :=
  Proofs.after_agrees O v

theorem beta_left (v : Tm S .pure Γ A) (k : Tm S .imp (A :: Γ) C)
    (l : Tm S .imp (B :: Γ) C) (hk : F.fits k) (hl : F.fits l) :
    ExprEq F (.case (.inl v.up) k l) (k.subst₁ v) :=
  Proofs.beta_left v k l hk hl

theorem beta_right (v : Tm S .pure Γ B) (k : Tm S .imp (A :: Γ) C)
    (l : Tm S .imp (B :: Γ) C) (hk : F.fits k) (hl : F.fits l) :
    ExprEq F (.case (.inr v.up) k l) (l.subst₁ v) :=
  Proofs.beta_right v k l hk hl

theorem beta_pair (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (k : Tm S .imp (B :: A :: Γ) C) (hk : F.fits k) :
    ExprEq F (.letpair (.pair v.up w.up) k) (k.subst₂ v w) :=
  Proofs.beta_pair v w k hk

theorem expand_constant (v : Tm S .pure Γ (.sum A B)) (k : Tm S .imp Γ C) (hk : F.fits k) :
    ExprEq F k (.case v.up k.wk k.wk) :=
  Proofs.expand_constant v k hk

theorem left_agrees (O : Observer F Γ C) (v : Tm S .pure Γ (.sum A B))
    (l : Tm S .imp (B :: Γ) C) (hl : F.fits l) :
    (O.left v l hl).Agrees v.wk (.inl (.var .z)) :=
  Proofs.left_agrees O v l hl

theorem right_agrees (O : Observer F Γ C) (v : Tm S .pure Γ (.sum A B))
    (k : Tm S .imp (A :: Γ) C) (hk : F.fits k) :
    (O.right v k hk).Agrees v.wk (.inr (.var .z)) :=
  Proofs.right_agrees O v k hk

end SSA.ExpressionReflection
