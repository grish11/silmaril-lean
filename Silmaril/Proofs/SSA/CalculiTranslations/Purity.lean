module

public import Silmaril.SSA.CalculiTranslations.Defs

public section

namespace SSA.CalculiTranslations.Proofs

variable {S : Sig} {ε : Eff} {Γ : Ctx S} {A : S.Ty}

private theorem free_up (a : Tm S .pure Γ A) : effectFree (a.up (ε := ε)) = true := by
  fun_induction Tm.up (ε := ε) a <;> simp_all [effectFree]

private theorem exists_pure (a : Tm S ε Γ A) (h : effectFree a = true) :
    ∃ v : Tm S .pure Γ A, a = v.up := by
  induction a with
  | var x => exact ⟨.var x, by simp only [Tm.up]⟩
  | unit => exact ⟨.unit, by simp only [Tm.up]⟩
  | eop | iter => cases h
  | pop p _ ih => obtain ⟨v, rfl⟩ := ih h; exact ⟨.pop p v, by simp only [Tm.up]⟩
  | inl _ ih => obtain ⟨v, rfl⟩ := ih h; exact ⟨.inl v, by simp only [Tm.up]⟩
  | inr _ ih => obtain ⟨v, rfl⟩ := ih h; exact ⟨.inr v, by simp only [Tm.up]⟩
  | abort _ ih => obtain ⟨v, rfl⟩ := ih h; exact ⟨.abort v, by simp only [Tm.up]⟩
  | let_ _ _ i j | pair _ _ i j | letpair _ _ i j =>
    simp only [effectFree, Bool.and_eq_true] at h
    obtain ⟨v, rfl⟩ := i h.1
    obtain ⟨w, rfl⟩ := j h.2
    first
    | exact ⟨.let_ v w, by simp only [Tm.up]⟩
    | exact ⟨.pair v w, by simp only [Tm.up]⟩
    | exact ⟨.letpair v w, by simp only [Tm.up]⟩
  | case _ _ _ i j k =>
    simp only [effectFree, Bool.and_eq_true] at h
    obtain ⟨v, rfl⟩ := i h.1
    obtain ⟨w, rfl⟩ := j h.2.1
    obtain ⟨z, rfl⟩ := k h.2.2
    exact ⟨.case v w z, by simp only [Tm.up]⟩

theorem effectFree_iff (a : Tm S ε Γ A) :
    effectFree a = true ↔ ∃ v : Tm S .pure Γ A, a = v.up := by
  exact ⟨exists_pure a, fun ⟨v, hv⟩ => hv.symm ▸ free_up v⟩

theorem embedding_purity (a : Tm S ε Γ A) : a.E.isPure = effectFree a := by
  induction a <;>
    simp_all [Tm.E, effectFree, EEC.Cmp.isPure, EEC.Val.isPure, EEC.Cmp.ret, EEC.Cmp.letF,
      EEC.Cmp.wk, EEC.Cmp.wk₁, EEC.Cmp.isPure_ren]

theorem isData_iff {B : Type} (a : EEC.VTy B) :
    isData a = true ↔ ∃ d, EEC.ofTy d = a := by
  constructor
  · intro h
    fun_induction isData a <;> simp_all
    · exact ⟨.base _, rfl⟩
    · exact ⟨.unit, rfl⟩
    · exact ⟨.zero, rfl⟩
    · rename_i a b i j
      obtain ⟨x, rfl⟩ := i
      obtain ⟨y, rfl⟩ := j
      exact ⟨.prod x y, rfl⟩
    · rename_i a b i j
      obtain ⟨x, rfl⟩ := i
      obtain ⟨y, rfl⟩ := j
      exact ⟨.sum x y, rfl⟩
  · rintro ⟨d, rfl⟩
    induction d <;> simp_all [isData]

theorem substitution_breaks_purity (S : Sig) (P : EEC.CTy S.Base) :
    (ignoreMap S P).isPure = true ∧
      ((ignoreMap S P).subst₁ (expandMap S P)).isPure = false ∧
      EEC.CEq EEC.Side.pure ((ignoreMap S P).subst₁ (expandMap S P)) .stoup := by
  exact ⟨rfl, rfl, EEC.CEq.let_beta _ _⟩

end SSA.CalculiTranslations.Proofs
