module

public import Silmaril.SSA.CalculiTranslations.Defs
public import Silmaril.SSA.SSASharing.Defs

public section

namespace SSA.CalculiTranslations.Proofs

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

open Sharing
variable {L : S.LTy} {P : S.CTy} {Δ : Ctx S}

private theorem tm_ren (a : Tm S ε Γ A) (ρ : Ren Γ Δ) : tmSize (a.ren ρ) = tmSize a := by
  induction a generalizing Δ <;> simp_all [Tm.ren, tmSize]

private theorem lab_ren (r : LTm S Γ L P) (ρ : Ren Γ Δ) : labSize (r.ren ρ) = labSize r := by
  induction r generalizing Δ <;> simp_all [LTm.ren, labSize, tm_ren]

private theorem lift_size {σ : Subst Γ Δ} (h : ∀ B (x : Var Γ B), tmSize (σ x) = 1) :
    ∀ B (x : Var (A :: Γ) B), tmSize (σ.lift x) = 1 := by
  intro B x
  cases x with
  | z => rfl
  | s x => exact (tm_ren _ _).trans (h _ x)

private theorem tm_up (v : Tm S .pure Γ A) : tmSize (v.up (ε := ε)) = tmSize v := by
  fun_induction Tm.up (ε := ε) v <;> simp_all [tmSize]

private theorem tm_sub (v : Tm S ε Γ A) (σ : Subst Γ Δ)
    (h : ∀ B (x : Var Γ B), tmSize (σ x) = 1) : tmSize (v.subst σ) = tmSize v := by
  induction v generalizing Δ <;> simp_all [Tm.subst, tmSize, tm_up, lift_size]
  case letpair i => exact i _ (lift_size (lift_size h))

private theorem lab_sub (v : LTm S Γ L P) (σ : Subst Γ Δ)
    (h : ∀ B (x : Var Γ B), tmSize (σ x) = 1) : labSize (v.subst σ) = labSize v := by
  induction v generalizing Δ <;> simp_all [LTm.subst, labSize, tm_sub, lift_size]
  case letpair i => exact i _ (lift_size (lift_size h))

private theorem atomic_sub (r : Reg S (A :: Γ) L) (v : Tm S .pure Γ A) (h : tmSize v = 1) :
    labSize (r.subst₁ v) = labSize r := by
  apply lab_sub
  intro B x
  cases x with
  | z => exact h
  | s => rfl

theorem Cren_size (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    labSize (a.Cren ρ r) ≤ labSize r + 15 * tmSize a := by
  induction a generalizing Δ L with
  | var | unit =>
    simp only [Tm.Cren, tmSize]
    rw [atomic_sub r _ (by rfl)]
    omega
  | pop _ _ i | eop _ _ i | inl _ i | inr _ i | abort _ i =>
    simp only [Tm.Cren, tmSize]
    refine Nat.le_trans (i _ _) ?_
    simp only [labSize, tmSize, LTm.wk₁, lab_ren]
    omega
  | let_ _ _ i j | pair _ _ i j =>
    simp only [Tm.Cren, tmSize]
    refine Nat.le_trans (i _ _) (Nat.le_trans (Nat.add_le_add_right (j _ _) _) ?_)
    simp only [labSize, tmSize, LTm.wk₁, lab_ren]
    omega
  | letpair _ _ i j =>
    simp only [Tm.Cren, tmSize]
    refine Nat.le_trans (i _ _) ?_
    simp only [labSize, tmSize]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (j _ _) _) _) ?_
    simp only [lab_ren]
    omega
  | @case _ _ X Y _ a b c i j k =>
    simp only [Tm.Cren, tmSize]
    refine Nat.le_trans (i _ _) ?_
    have hl := j (ρ.comp (Ren.wk (A := .sum X Y))).lift (.app .stoup (.var .z))
    have hr := k (ρ.comp (Ren.wk (A := .sum X Y))).lift (.app .stoup (.var .z))
    simp only [labSize, tmSize, LTm.wk₁, lab_ren] at hl hr ⊢
    omega
  | @iter _ X _ a b i j =>
    simp only [Tm.Cren, tmSize]
    refine Nat.le_trans (i _ _) ?_
    have hb := j (ρ.comp (Ren.wk (A := X))).lift LTm.jump
    simp only [LTm.jump, labSize, tmSize, LTm.wk₁, lab_ren] at hb ⊢
    omega

theorem tests_size (S : Sig) (n : Nat) :
    labSize (tests S true n) = 3 + 10 * n ∧ labSize (tests S false n) + 2 = 5 * 2 ^ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp [tests, labSize, tmSize, LTm.wk, lab_ren, pow_succ]
    omega

theorem pairs_size (S : Sig) (n : Nat) :
    tmSize (pairs S true n) = 1 + 4 * n ∧ tmSize (pairs S false n) + 1 = 2 * 2 ^ n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp [pairs, tmSize, pow_succ]
    omega

theorem pairs_equation (S : Sig) (n : Nat) : VEqv (pairs S true n) (pairs S false n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    let v := pairs S true n
    have h : VEqv (.let_ v (.pair (.var .z) (.var .z))) (.pair v v) := by
      simpa only [Tm.subst₁, Tm.subst, Subst.cons, Tm.up_pure] using
        VEqv.let_beta v (.pair (.var .z) (.var .z))
    exact h.trans (.pair_congr ih ih)

theorem tests_equation (S : Sig) (n : Nat) : LEqv (tests S true n) (tests S false n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    let r := tests S true n
    have h : LEqv (.app (.lam (A := .unit) (r.wk (B := .unit)).wk₁) .unit)
        ((tests S false n).wk (B := .unit)) := by
      refine (LEqv.arr_beta _ _).trans ?_
      rw [LTm.wk_wk₁, LTm.subst₁_wk]
      exact ih.wk
    refine (LEqv.slet_beta _ _).trans ?_
    exact .case_congr (.refl _) h h

end SSA.CalculiTranslations.Proofs
