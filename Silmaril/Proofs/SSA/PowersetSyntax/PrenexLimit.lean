module

public import Silmaril.SSA.PowersetSyntax.PrenexDefs
import Silmaril.Proofs.SSA.PowersetSyntax.PrenexTest

/-! # Why no choice of a common telescope, ghost terms or frames works -/

public section

namespace Silmaril.SSA.PowersetSyntax.Proofs.PrenexLimit

open PrenexTest PrenexExample

variable {B : Base} {E : Existing B} {Δ : List B.lang.Kind} {b : Bool}

private theorem allowed_exit (γ : Env b Δ) (w : Bool) : ¬ holds γ (allowed .exit) w := by
  rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> cases h

/-- No input passing either test can type the suffix. -/
private theorem reject {ρ : Names B.lang [.unit] Δ} {Q : Label B.lang Δ (.arr .unit)}
    {U : Refine B.lang Δ .reg} (h : Typing (bare B.lang) (contracts E) (suffix B) Δ ρ U Q) :
    ∀ (γ : Env b Δ) w, ¬ holds γ U w := by
  induction h with
  | head a =>
    obtain ⟨e, F, rfl, _⟩ := a
    intro γ w k
    obtain ⟨z, j⟩ := left_exists k
    rw [Contract.input, holds_sub] at j
    exact allowed_exit _ z j
  | empty a => cases a; exact fun _ _ h => h
  | conseq _ sub _ ih => exact fun γ w h => ih γ w (entails sub γ w h)
  | either _ _ i j => exact fun γ w h => h.elim (i γ w) (j γ w)
  | exists_ _ ih => exact fun γ w ⟨x, h⟩ => ih (extend x γ) w h
  | frame_ F _ ih => exact fun γ _ k => (left_exists k).elim (fun z j => ih γ z j)

private def badEnv : Env true Δ
  | .inl _, _ => ()
  | .inr .param, _ => ⟨(), rfl⟩
  | .inr .ghost, _ => .bad

/-- An environment in the empty-parameter test rules out every
term of the parameter sort. So a ghost of the second color can
only be a variable, and we can change it to the bad color. -/
private theorem change_color (e : Expr B.lang Δ (.inr .ghost))
    (γ : Env false Δ) (δ : Env true Δ) (h : term δ e = .second) :
    term badEnv e = .bad := by
  cases e with
  | var => rfl
  | call f args =>
    cases f with
    | first => cases h
    | fromParam => exact Bool.noConfusion (term γ (args .here)).2

variable {ρ : Names B.lang [] Δ} {Q : Label B.lang Δ (.arr .unit)} {U : Form B.lang Δ}

/-- The input consumes the full resource. Any frame must then pass
at empty, hence also at the bad ghost. This would type the suffix
on an input the second instruction cannot accept. -/
private theorem incompatible_step (h : step E Δ ρ U Q) (γ : Env false Δ) (δ : Env true Δ) :
    ¬ holds δ U true := by
  obtain ⟨e, F, rfl, k⟩ := h
  rintro (⟨h, empty⟩ | ⟨no, _⟩)
  · have he : term badEnv e = .bad := change_color e γ δ h.2
    let η : Env true (.inl .unit :: Δ) := extend () badEnv
    apply reject k η true
    refine .inl ⟨⟨rfl, ?_⟩, ?_⟩
    · exact (term_up (a := .inl .unit) badEnv () e).trans he
    · change holds (extend (a := .inl .unit) () badEnv) F.up false
      rw [holds_up]
      exact empty_independent F δ badEnv empty
  · exact Bool.noConfusion no.1

private theorem incompatible_choices (h : Choices (step E) ρ Q U) (γ : Env false Δ) (δ : Env true Δ) :
    ¬ holds δ U true := by
  induction h with
  | empty => exact id
  | one h => exact incompatible_step h γ δ
  | join _ _ i j => exact fun k => k.elim i j

private theorem incompatible (h : Prenex (step E) Δ ρ U Q) :
    ∀ (γ : Env false Δ) (δ : Env true Δ), holds γ U true → ¬ holds δ U true := by
  induction h with
  | choices c => exact fun γ δ _ => incompatible_choices c γ δ
  | bind _ ih =>
    rintro γ δ ⟨x, a⟩ ⟨y, b⟩
    exact ih (extend x γ) (extend y δ) a b

/-- Each interpretation accepts a different disjunct. A common
telescope would have to admit witnesses in both interpretations. -/
theorem no_prenex (E : Existing B) (Q : Label B.lang [] (.arr .unit)) :
    ¬ ∃ V, Entails (bare B.lang) (allowed .entry) V ∧ Prenex (step E) [] (names B) V Q := by
  rintro ⟨V, h, k⟩
  let γ : Env false (B := B) [] := fun x => nomatch x
  let δ : Env true (B := B) [] := fun x => nomatch x
  exact incompatible k γ δ (entails h γ true (.inl ⟨rfl, rfl⟩))
    (entails h δ true (.inr ⟨⟨(), rfl⟩, rfl, rfl⟩))

end Silmaril.SSA.PowersetSyntax.Proofs.PrenexLimit
