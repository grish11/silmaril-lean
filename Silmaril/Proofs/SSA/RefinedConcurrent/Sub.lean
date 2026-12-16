module

public import Silmaril.SSA.RefinedConcurrent.Defs

/-!
# Agreement under binders

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {ν : Mode} {D : CAssn T Γ}

/-- Unchanged inhale annotations need no global availability test here. -/
theorem agree_self (r : CTm T Γ l P) : Agree ν D r r := by
  induction r <;> constructor
  all_goals first
    | exact fun _ _ => rfl
    | exact ⟨rfl, fun _ _ => rfl⟩
    | exact fun _ _ _ => rfl
    | exact fun _ => Or.inl rfl
    | apply_assumption

private def Maps {Γ Δ : Ctx S} (D : CAssn T Γ) (E : CAssn T Δ) (σ τ : Subst Γ Δ) :=
  ∀ δ : I.env Δ, (E.sat δ).Nonempty → (D.sat (I.substEnv σ δ)).Nonempty ∧ I.substEnv σ δ = I.substEnv τ δ

variable {E : CAssn T Δ} {σ τ : Subst Γ Δ}

private theorem Maps.lift (h : Maps D E σ τ) {A : S.Ty} :
    Maps (D.wk (A := A)) E.wk σ.lift τ.lift := by
  rintro ⟨δ, a⟩ hd
  obtain ⟨h1, h2⟩ := h δ hd
  rw [I.substEnv_lift, I.substEnv_lift]
  exact ⟨h1, by rw [h2]⟩

private theorem Maps.value (h : Maps D E σ τ) {A : S.Ty} {v w : Tm S .pure Γ A}
    (hv : EqualAt D v w) : EqualAt E (v.subst σ) (w.subst τ) := by
  intro δ hd
  obtain ⟨h1, h2⟩ := h δ hd
  rw [I.val_subst, I.val_subst, hv _ h1, h2]

private theorem Maps.family (h : Maps D E σ τ) {A : S.Ty} {U V : Assn I (A :: Γ)}
    (hu : FamilyAt D U V) : FamilyAt E (U.substS σ.lift) (V.substS τ.lift) := by
  intro δ hd a
  obtain ⟨h1, h2⟩ := h δ hd
  change U.sat (I.substEnv σ.lift (δ, a)) = V.sat (I.substEnv τ.lift (δ, a))
  rw [I.substEnv_lift, I.substEnv_lift, hu _ h1, h2]

private theorem Maps.formula (h : Maps D E σ τ) {U V : FmlIn T Γ} (hu : FormulaAt D U V) :
    FormulaAt E (U.subst σ) (V.subst τ) := by
  refine ⟨hu.1, fun δ hd => ?_⟩
  obtain ⟨h1, h2⟩ := h δ hd
  change U.at (I.substEnv σ δ) = V.at (I.substEnv τ δ)
  rw [hu.2 _ h1, h2]

private theorem map_agree {r s : CTm T Γ l P} (a : Agree ν D r s) (h : Maps D E σ σ) :
    Agree ν E (r.subst σ) (s.subst σ) := by
  induction a generalizing Δ <;> constructor
  all_goals try first
    | exact h.value ‹_›
    | exact h.formula ‹_›
    | exact h.family ‹_›
    | apply_assumption; first | exact h | exact h.lift | exact h.lift.lift
  rename_i A U V r s h₁ hav _ _
  intro e
  rcases hav e with eq | hv
  · exact Or.inl (by rw [eq])
  · exact Or.inr (hv.substS σ)

private theorem map_self (r : CTm T Γ l P) (ha : ν = .tot → Available r) (h : Maps D E σ τ) :
    Agree ν E (r.subst σ) (r.subst τ) := by
  induction r generalizing Δ <;> constructor
  all_goals first
    | exact h.value (fun _ _ => rfl)
    | exact h.formula ⟨rfl, fun _ _ => rfl⟩
    | exact h.family (fun _ _ _ => rfl)
    | exact fun e => Or.inr (Assn.Avail.substS (ha e).1 τ)
    | apply_assumption <;> first
        | exact ha
        | exact fun e => (ha e).1
        | exact fun e => (ha e).2
        | exact h
        | exact h.lift
        | exact h.lift.lift

theorem agree_wk {r s : CTm T Γ l P} (a : Agree ν D r s) (A : S.Ty) :
    Agree ν (D.wk (A := A)) r.wk s.wk := by
  rw [CTm.wk_eq_subst, CTm.wk_eq_subst]
  apply map_agree a
  intro δ hd
  obtain ⟨δ, a⟩ := δ
  change (D.sat (I.substEnv Subst.wk (δ, a))).Nonempty ∧ _
  rw [I.substEnv_wk]
  exact ⟨hd, rfl⟩

theorem agree_subst (r : CTm T Γ l P) (ha : ν = .tot → Available r)
    (h : ∀ δ, (E.sat δ).Nonempty → I.substEnv σ δ = I.substEnv τ δ) :
    Agree ν E (r.subst σ) (r.subst τ) :=
  map_self (D := .top) r ha (fun δ hd => ⟨⟨emp, trivial⟩, h δ hd⟩)

theorem agree_values {A : S.Ty} (r : CTm T (A :: Γ) l P) {v w : Tm S .pure Γ A}
    (ha : ν = .tot → Available r) (hv : EqualAt D v w) :
    Agree ν D (r.subst₁ v) (r.subst₁ w) :=
  agree_subst r ha (fun γ h => by rw [I.substEnv_cons, I.substEnv_cons, hv γ h])

theorem agree_reindex {r s : CTm T Γ l P} (a : Agree ν D r s) (σ : Subst Γ Δ) :
    Agree ν (D.substS σ) (r.subst σ) (s.subst σ) := by
  apply map_agree a
  intro δ hd
  change (D.sat (T.parts.substEnv σ δ)).Nonempty at hd
  rw [T.substEnv_eq] at hd
  exact ⟨hd, rfl⟩

end SSA.RefinedConcurrent.Proofs
