module

public import Silmaril.SSA.ExpressionReflection.Model.Thms
public import Silmaril.SSA.LexEquations.Finite.Thms

/-! Syntactic observations at a fixed answer type. -/

@[expose] public section

namespace SSA.ExpressionReflection

open LexEquations

variable {S : Sig} {Γ Δ : Ctx S} {A B C : S.Ty} {F : Fragment}

/-- A predicate constant on derivations at the original fragment bound. -/
structure Observer (F : Fragment) (Γ : Ctx S) (C : S.Ty) where
  sees : Tm S .imp Γ C → Prop
  respects : ∀ {a b}, ExprEq F a b → sees a = sees b

namespace Observer

/-- Two values are interchangeable in every continuation for this observer. -/
def Agrees (O : Observer F Γ C) (v w : Tm S .pure Γ A) : Prop :=
  ∀ k : Tm S .imp (A :: Γ) C, F.fits k → O.sees (k.subst₁ v) = O.sees (k.subst₁ w)

/-- A new context preserves atomic names and all previous agreements. -/
def Extends (P : Observer F Δ C) (O : Observer F Γ C) (ρ : Ren Γ Δ) : Prop :=
  (∀ b, Function.Injective (fun x : Names Γ b => ρ x)) ∧
    ∀ ⦃A : S.Ty⦄ {v w : Tm S .pure Γ A}, O.Agrees v w → P.Agrees (v.ren ρ) (w.ren ρ)

/-- Observe a continuation after a fixed computation. -/
def after (O : Observer F Γ C) (a : Tm S .imp Γ A) (ha : F.fits a) : Observer F (A :: Γ) C :=
  ⟨fun k => O.sees (.let_ a k), fun h => O.respects (.let_congr (.refl _ ha) h)⟩

/-- Isolate the left branch of a pure test, keeping a fixed right branch. -/
def left (O : Observer F Γ C) (v : Tm S .pure Γ (.sum A B)) (l : Tm S .imp (B :: Γ) C)
    (hl : F.fits l) : Observer F (A :: Γ) C :=
  ⟨fun k => O.sees (.case v.up k l),
    fun h => O.respects (.case_congr (.refl _ (F.fits_up v)) h (.refl _ hl))⟩

/-- Isolate the right branch. -/
def right (O : Observer F Γ C) (v : Tm S .pure Γ (.sum A B)) (k : Tm S .imp (A :: Γ) C)
    (hk : F.fits k) : Observer F (B :: Γ) C :=
  ⟨fun l => O.sees (.case v.up k l),
    fun h => O.respects (.case_congr (.refl _ (F.fits_up v)) (.refl _ hk) h)⟩

end Observer
end SSA.ExpressionReflection
