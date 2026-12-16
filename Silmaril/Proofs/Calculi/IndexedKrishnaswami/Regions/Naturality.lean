module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Signature

public section

namespace Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions

open _root_.SSA.Indexed.MLIR.Regions Silmaril.MLIR.Institution CategoryTheory

variable {S T : Vocabulary} {n l : Nat} {Γ : Fin n → S.Ty} {Θ : Fin l → Wire S} {s : S.Ty}

-- Allow the two presentations of the flattened profile to agree propositionally.
private theorem app_congr {k m : Nat} {X Y : Fin k → Wire S} {Z : Fin m → Wire S}
    (mk : ∀ {X'}, X' = Y → Prim S (profile X' Z)) (h : X = Y)
    (u : Block (target S) Θ X) (v : Block (target S) Θ Y)
    (b : ∀ r, Block (target S) ((profile X Z).param r) ((profile X Z).yield r))
    (i : Fin m) (hu : ∀ j, HEq (u j) (v j)) :
    Term.app (S := target S) (mk h) u b i =
      Term.app (S := target S) (mk rfl) v (fun r => Fin.elim0 r) i := by
  subst X
  rw [funext fun j => eq_of_heq (hu j), show b = _ from funext fun r => Fin.elim0 r]

theorem freeze_map (f : S ⟶ T) (t : Term S Γ s) :
    (freeze (Θ := Θ) t).map (rename f) = freeze (Θ := Wire.map f ∘ Θ) (t.map f) := by
  induction t with
  | @var n Γ i =>
    exact congrArg₂ (fun u b => Term.app (S := target T) (Prim.proj (f.sort ∘ Γ) i) u b 0)
      (funext fun j => Fin.elim0 j) (funext fun r => Fin.elim0 r)
  | @app n Γ a p o args bodies i ih hb =>
    apply app_congr (fun h => Prim.lift (f.sort ∘ Γ) (f.symbol o) h)
    intro j
    dsimp only [Function.comp_def, profile, Profile.map]
    cases order a j with
    | inl k => exact heq_of_eq (ih k)
    | inr x => exact heq_of_eq (hb x.1 x.2)

theorem direct_map (f : S ⟶ T) (t : Term S Γ s) :
    (direct t).map (rename f) = direct (t.map f) := by
  induction t with
  | var i => rfl
  | @app n Γ a p o args bodies i ih _ =>
    apply app_congr (fun h => Prim.call (f.symbol o) h)
    intro j
    dsimp only [Function.comp_def, profile, Profile.map]
    cases order a j with
    | inl k => exact heq_of_eq (ih k)
    | inr x => exact heq_of_eq (freeze_map (Θ := data ∘ Γ) f (bodies x.1 x.2))

theorem freeze_subst {m : Nat} {Ξ : Fin m → Wire S} (σ : Block (target S) Ξ Θ)
    (t : Term S Γ s) : (freeze t).subst σ = freeze (Θ := Ξ) t := by
  induction t with
  | @var n Γ i =>
    exact congrArg (fun u => Term.app (S := target S) (Prim.proj Γ i) u (fun r => Fin.elim0 r) 0)
      (funext fun j => Fin.elim0 j)
  | @app n Γ a p o args bodies i ih hb =>
    apply app_congr (fun h => Prim.lift Γ o h) rfl
    intro j
    dsimp only [Function.comp_def, profile]
    cases order a j with
    | inl k => exact heq_of_eq (ih k)
    | inr x => exact heq_of_eq (hb x.1 x.2)

theorem direct_subst {m : Nat} {Δ : Fin m → S.Ty} (σ : Block S Δ Γ)
    (t : Term S Γ s) : (direct t).subst (lower σ) = direct (t.subst σ) := by
  induction t with
  | var i => rfl
  | @app n Γ a p o args bodies i ih _ =>
    apply app_congr (fun h => Prim.call o h) rfl
    intro j
    dsimp only [Function.comp_def, profile]
    cases order a j with
    | inl k => exact heq_of_eq (ih k σ)
    | inr x => exact heq_of_eq (freeze_subst (lower σ) (bodies x.1 x.2))

end Silmaril.Proofs.Calculi.IndexedKrishnaswami.Regions
