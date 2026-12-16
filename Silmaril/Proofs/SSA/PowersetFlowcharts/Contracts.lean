module

public import Silmaril.SSA.PowersetFlowcharts.Contracts.Defs

public section

namespace Silmaril.SSA.PowersetFlowcharts.Proofs

open _root_.SSA AssertionPowerset PowersetComparison

variable {H : Type} [SepAlg H] {S : Sig} (C : Spec H S)
  (a : Actions C) (k : Contracts C) {Γ : Ctx S} {L : S.LTy} {P : S.CTy}

private theorem env_bijective (Γ : Ctx S) : Function.Bijective (env (Γ := Γ) a) := by
  induction Γ with
  | nil => exact Function.bijective_id
  | cons _ _ ih =>
    refine ⟨?_, ?_⟩
    · rintro ⟨γ, x⟩ ⟨δ, y⟩ e
      have yx := congrArg Prod.snd e
      exact Prod.ext (ih.1 (congrArg Prod.fst e)) yx
    · rintro ⟨γ, x⟩
      obtain ⟨δ, e⟩ := ih.2 γ
      exact ⟨(δ, x), Prod.ext e rfl⟩

theorem inputs_bijective (Γ : Ctx S) : Function.Bijective (inputs C (Γ := Γ) a k) := by
  have e (D : Spec H S) : Function.Bijective (D.restore (Γ := Γ)) ∧
      Function.Bijective (D.forget (Γ := Γ)) := by
    let b : D.impl.ctx Γ ≃ D.Env Γ := ⟨D.restore, D.forget, D.forget_restore, D.restore_forget⟩
    exact ⟨b.bijective, b.symm.bijective⟩
  exact (e (interpret C a k)).1.comp ((e (replace C a)).2.comp (env_bijective C a Γ))

theorem run_interpret (t : LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) :
    (interpret C a k).run t (inputs C a k γ) x = read C a t γ x := by
  rw [read, Spec.run_eq_erased, Spec.run_eq_erased]
  unfold Spec.erased inputs
  rw [Spec.forget_restore]
  cases P <;> rfl

variable {C a k} {F : Set S.EOp} {t s : LTm S Γ L P}
  {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}

theorem unrestricted_valid
    (v : ∀ f ∉ F, ∀ z i, Triple ((C.contract f z).pre i) (C.impl.eop f z)
      ((C.contract f z).post i))
    (ha : ∀ f ∉ F, a f = C.impl.eop f) : (interpret C a (unrestricted C F)).Valid := by
  intro f z
  change ∀ i, Triple ((unrestricted C F f z).pre i) (a f z) ((unrestricted C F f z).post i)
  by_cases h : f ∈ F
  · rw [show unrestricted C F f = _ from ite_eq_left h]
    exact fun _ => Set.empty_subset _
  · rw [show unrestricted C F f = C.contract f from ite_eq_right h, ha f h]
    exact v f h z

theorem varying_iff
    (v : ∀ f ∉ F, ∀ z i, Triple ((C.contract f z).pre i) (C.impl.eop f z)
      ((C.contract f z).post i)) : Varying C F t s W R ↔ Universal C F t s W R := by
  constructor
  · intro h a ha γ x
    have e := h a (unrestricted C F) ha (fun _ hf => ite_eq_right hf)
      (unrestricted_valid v ha) γ x
    rwa [run_interpret, run_interpret] at e
  · intro h a k ha _ _ γ x
    rw [run_interpret, run_interpret]
    exact h a ha γ x

end Silmaril.SSA.PowersetFlowcharts.Proofs
