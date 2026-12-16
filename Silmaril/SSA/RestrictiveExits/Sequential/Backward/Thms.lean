module

public import Silmaril.SSA.RestrictiveExits.Sequential.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Represent

/-! Public calculation laws for the sequential precondition used in the
extension of Neel Krishnaswami's base calculus. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace Silmaril.SSA.RestrictiveExits.Sequential

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W} {Γ Δ : Ctx S} {l : S.LTy} {p : S.CTy}
  {T : Specs I} {B : S.Ty}

theorem wp_mono (u : RTm I Γ l p) (γ : I.env Γ) : Monotone (wp T B u γ) :=
  Proofs.mono u γ

theorem wp_ren (u : RTm I Γ l p) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    wp T B (u.ren ρ) δ = wp T B u (I.renEnv ρ δ) :=
  Proofs.wp_ren u ρ δ

theorem wp_smul (π : FinPerm N) (u : RTm I Γ l p) (γ : I.env Γ)
    {C D : Family W (I.lab l)} (h : ∀ x w, w ∈ C x → π • w ∈ D (π • x)) :
    ∀ x w, w ∈ wp T B u γ C x → π • w ∈ wp T B u (π • γ) D (π • x) :=
  Proofs.perm π u γ h

theorem residual_smul (π : FinPerm N) {f : S.EOp} {a : I.ty (S.esrc f)}
    {g : I.ty (T.sp f).G} {z : I.ty B} {C D : Family W (I.ty (S.etrg f))}
    (h : ∀ x w, w ∈ C x → π • w ∈ D (π • x)) {d : W} (hd : d ∈ residual T B f a g z C) :
    π • d ∈ residual T B f (π • a) (π • g) (π • z) D :=
  Proofs.residual_perm π h hd

theorem label_of_family {k : S.LTy} (C : I.env Γ → Family W (I.lab k))
    (h : ∀ (π : FinPerm N) γ x w, w ∈ C γ x → π • w ∈ C (π • γ) (π • x)) :
    ∃ M : LTyR I Γ k, ∀ γ, M.at γ = C γ :=
  ⟨Proofs.represent k C h, Proofs.represent_at C h⟩

theorem greatest_unroll {X Y : Type} {f : (X → Set Y) → X → Set Y} (h : Monotone f) :
    greatest f = f (greatest f) :=
  RestrictiveExits.Proofs.unroll h

end Silmaril.SSA.RestrictiveExits.Sequential
