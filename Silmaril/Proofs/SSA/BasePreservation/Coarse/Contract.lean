module

public import Silmaril.SSA.BasePreservation.Coarse.Defs

/-! Push the chosen ghost witness through separating frames and read-only invariants. -/

public section

namespace SSA.BasePreservation.Coarse.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}

variable {μ : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}
  {Q : Assn (model N) (A :: Γ)} {v : Tm sig .pure Γ A} {r : RTm (model N) (A :: Γ) l .reg}

private def HasPart (Q : Assn (model N) (A :: Γ)) (γ : (model N).env Γ) (w : Heap N) :=
  ∃ a p f, p ∈ Q.sat (γ, a) ∧ Join p f w

private theorem part_join {γ : (model N).env Γ} {p q w : Heap N} (h : HasPart Q γ p) (j : Join p q w) :
    HasPart Q γ w := by
  obtain ⟨a, u, f, hu, hf⟩ := h
  obtain ⟨g, _, hg⟩ := join_assoc hf j
  exact ⟨a, u, g, hu, hg⟩

private theorem skip (γ : (model N).env Γ) (b : (model N).ty B) (a : (model N).ty A) :
    (Q.ren (Ren.wk (A := B)).lift).sat ((γ, b), a) = Q.sat (γ, a) := by
  simp only [Assn.ren, Assn.map, (model N).renEnv_lift, (model N).renEnv_wk]

private def Owned : Site.J N → Prop
  | .reg (Γ := Γ) _ _ t P _ => ∀ A (Q : Assn (model N) (A :: Γ)) r, t = .observe A Q r →
      ∀ γ w, w ∈ P.sat γ → HasPart Q γ w
  | _ => True

private theorem owned {j : Site.J N} (d : Proven j) : Owned j := by
  induction d with
  | observe e _ _ _ =>
    rintro A Q r h γ w ⟨p, f, hp, _, hj⟩
    cases h
    exact ⟨_, p, f, hp, hj⟩
  | eqEffectReg _ _ _ ih _ _ | forgetReg _ ih | subEffectReg _ _ ih | narrowReg _ _ ih
  | thenReg _ _ ih => exact ih
  | conseq _ hp ih => exact fun _ _ _ h γ w hw => ih _ _ _ h γ w (hp γ hw)
  | or _ _ ih k => exact fun _ _ _ h γ w hw => hw.elim (ih _ _ _ h γ w) (k _ _ _ h γ w)
  | exReg _ ih =>
    rintro A Q r rfl γ w ⟨b, hb⟩
    obtain ⟨a, p, f, hp, hj⟩ := ih _ _ _ rfl (γ, b) w hb
    exact ⟨a, p, f, by rwa [skip] at hp, hj⟩
  | bot => exact fun _ _ _ _ _ _ h => h.elim
  | frameReg _ _ ih =>
    rintro _ _ _ h γ _ ⟨p, _, hp, _, hj⟩
    exact part_join (ih _ _ _ h γ p hp) hj
  | roInv _ _ _ _ _ ih =>
    rintro _ _ _ h γ _ ⟨p, _, ⟨hp, _⟩, _, hj⟩
    exact part_join (ih _ _ _ h γ p hp) hj
  | _ => first | exact trivial | intro _ _ _ h; cases h

private theorem witness_eq (hf : ∀ γ, (Q.fam γ).Functional) {γ : (model N).env Γ} {a : (model N).ty A}
    {p f w : Heap N} (hp : p ∈ Q.sat (γ, a)) (j : Join p f w) (hw : w ∈ (enabled Q v).sat γ) :
    a = (model N).val v γ := by
  obtain ⟨q, _, hq, _, hj⟩ := hw
  exact hf γ (join_comm j) (join_comm hj) hp hq

private theorem shrink (hf : ∀ γ, (Q.fam γ).Functional) {γ : (model N).env Γ}
    {p q w : Heap N} (h : HasPart Q γ p) (j : Join p q w) (hw : w ∈ (enabled Q v).sat γ) :
    p ∈ (enabled Q v).sat γ := by
  obtain ⟨a, u, f, hu, hj⟩ := h
  obtain ⟨_, _, hj'⟩ := join_assoc hj j
  rw [witness_eq hf hu hj' hw] at hu
  exact ⟨u, f, hu, trivial, hj⟩

end SSA.BasePreservation.Coarse.Proofs
