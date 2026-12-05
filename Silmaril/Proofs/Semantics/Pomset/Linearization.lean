module

public import Silmaril.Proofs.Semantics.Pomset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.FinRange

/-!
# Linearisations of composed pomsets

Proofs behind the linearisation laws of `Silmaril.Semantics.Pomset.Thms`:
linearisations (the paper's `Lin(P)`) transport along `Iso`; a linearisation of `P;Q`
is a linearisation of `P` followed by one of `Q`, and conversely; the linearisation of
a list pomset is the list; and every entry of a linearisation is the label of an event.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.Pomset.Linearization

open Silmaril.Semantics Silmaril.Semantics.Pomset

universe u w v

variable {α : Type v}

theorem lin_finite {P : Pomset.{u} α} {Λ : List α} (h : P.IsLinearization Λ) : Finite P.E := by
  obtain ⟨f, -, -⟩ := h
  exact Finite.of_equiv _ f

theorem lin_of_iso {P : Pomset.{u} α} {Q : Pomset.{w} α} {Λ : List α}
    (h : P.IsLinearization Λ) (e : Iso P Q) : Q.IsLinearization Λ := by
  obtain ⟨f, hl, ho⟩ := h
  refine ⟨f.trans e.toEquiv, fun i => ?_, fun i j hij => ho i j ?_⟩
  · simp [e.label_eq, hl]
  · simpa [e.lt_iff] using hij

theorem lin_label_mem {P : Pomset.{u} α} {Λ : List α} (h : P.IsLinearization Λ) {a : α}
    (ha : a ∈ Λ) : ∃ e, P.label e = a := by
  obtain ⟨f, hl, -⟩ := h
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  exact ⟨f i, hl i⟩

/-- An infinite pomset has no linearisation. -/
theorem not_lin_of_infinite {P : Pomset.{u} α} (hP : ¬ Finite P.E) (Λ : List α) :
    ¬ P.IsLinearization Λ := fun h => hP (lin_finite h)

/-- The only linearisation of a list pomset is the list. -/
theorem lin_ofList {l Λ : List α} (h : (ofList l).IsLinearization Λ) : Λ = l := by
  obtain ⟨f, hl, ho⟩ := h
  let g : Fin Λ.length ≃ Fin l.length := f
  have hl' : ∀ i, l.get (g i) = Λ.get i := hl
  have ho' : ∀ i j, g i < g j → i < j := ho
  have hmono : StrictMono g.symm := fun a b hab => ho' _ _ (by simpa using hab)
  let e : Fin l.length ≃o Fin Λ.length :=
    StrictMono.orderIsoOfSurjective g.symm hmono g.symm.surjective
  have hval : ∀ i, (g i : ℕ) = i := by
    intro i
    have h₁ := Fin.coe_orderIso_apply e (g i)
    have h₂ : e (g i) = i := g.symm_apply_apply i
    rw [h₂] at h₁
    exact h₁.symm
  have hlen : Λ.length = l.length := by simpa using Fintype.card_congr g
  apply List.ext_get hlen
  intro n h₁ h₂
  rw [← hl' ⟨n, h₁⟩]
  congr 1
  exact Fin.ext (hval _)

/-- The only linearisation of `{a}` is `[a]`. -/
theorem lin_single {a : α} {Λ : List α} (h : (single.{u} a).IsLinearization Λ) : Λ = [a] := by
  obtain ⟨f, hl, -⟩ := h
  let g : Fin Λ.length ≃ PUnit.{u + 1} := f
  have hlen : Λ.length = 1 := by simpa using Fintype.card_congr g
  match Λ, hlen with
  | [b], _ => simpa [single] using (hl ⟨0, by simp⟩).symm

/-- `lin_concat` on the concrete carrier `P.E ⊕ Q.E`. -/
theorem lin_sum {P Q : Pomset.{u} α} {Λ : List α} (f : Fin Λ.length ≃ P.E ⊕ Q.E)
    (hl : ∀ i, Sum.elim P.label Q.label (f i) = Λ.get i)
    (ho : ∀ i j, concatLt P Q (f i) (f j) → i < j) :
    ∃ Λ₁ Λ₂, Λ = Λ₁ ++ Λ₂ ∧ P.IsLinearization Λ₁ ∧ Q.IsLinearization Λ₂ := by
  classical
  have key : ∀ i j, (f j).isLeft = true → ¬ (f i).isLeft = true → j < i := by
    intro i j hj hi
    apply ho
    rcases hfj : f j with a | a <;> rcases hfi : f i with b | b <;>
      simp_all [concatLt]
  let k := (Finset.univ.filter fun i => (f i).isLeft = true).card
  have hS : ∀ i, (f i).isLeft = true ↔ (i : ℕ) < k := by
    intro i
    constructor
    · intro hi
      have hsub : Finset.Iic i ⊆ Finset.univ.filter fun i => (f i).isLeft = true := by
        intro j hj
        simp only [Finset.mem_Iic] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hj'
        exact absurd (key j i hi hj') (not_lt.mpr hj)
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro hi
      by_contra hi'
      have hsub : (Finset.univ.filter fun i => (f i).isLeft = true) ⊆ Finset.Iio i := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simpa using key i j hj hi'
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      change k ≤ _ at this
      omega
  have hk : k ≤ Λ.length := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin Λ.length))
      fun i => (f i).isLeft = true
    simpa using this
  have hlen₁ : (Λ.take k).length = k := by simp [hk]
  have hlen₂ : (Λ.drop k).length = Λ.length - k := by simp
  have hL : ∀ (i : Fin (Λ.take k).length), (f ⟨i, by omega⟩).isLeft = true :=
    fun i => (hS _).mpr (by simp only; omega)
  have hR : ∀ (i : Fin (Λ.drop k).length), (f ⟨k + i, by omega⟩).isRight = true := by
    intro i
    have := (hS ⟨k + i, by omega⟩).not.mpr (by simp)
    simpa using this
  have hinl : ∀ p, ((f.symm (.inl p) : Fin Λ.length) : ℕ) < k := fun p =>
    (hS _).mp (by simp)
  have hinr : ∀ q, k ≤ ((f.symm (.inr q) : Fin Λ.length) : ℕ) := fun q => by
    have := (hS (f.symm (.inr q))).not.mp (by simp)
    omega
  let e₁ : Fin (Λ.take k).length ≃ P.E :=
    { toFun := fun i => (f ⟨i, by omega⟩).getLeft (hL i)
      invFun := fun p => ⟨f.symm (.inl p), by have := hinl p; omega⟩
      left_inv := fun i => by
        apply Fin.ext
        simp
      right_inv := fun p => by simp }
  let e₂ : Fin (Λ.drop k).length ≃ Q.E :=
    { toFun := fun i => (f ⟨k + i, by omega⟩).getRight (hR i)
      invFun := fun q => ⟨f.symm (.inr q) - k, by have := hinr q; omega⟩
      left_inv := fun i => by
        apply Fin.ext
        simp
      right_inv := fun q => by
        have := hinr q
        have h' : (⟨k + ((f.symm (.inr q) : ℕ) - k), by omega⟩ : Fin Λ.length) =
            f.symm (.inr q) := Fin.ext (by simp only; omega)
        simp [h'] }
  refine ⟨Λ.take k, Λ.drop k, (List.take_append_drop k Λ).symm, ⟨e₁, fun i => ?_, ?_⟩,
    ⟨e₂, fun i => ?_, ?_⟩⟩
  · have h₁ := hl ⟨i, by omega⟩
    rw [← Sum.inl_getLeft _ (hL i)] at h₁
    simp only [List.get_eq_getElem, List.getElem_take, Sum.elim_inl] at h₁ ⊢
    exact h₁
  · intro i j hij
    have := ho ⟨i, by omega⟩ ⟨j, by omega⟩ (by
      rw [← Sum.inl_getLeft _ (hL i), ← Sum.inl_getLeft _ (hL j)]
      exact hij)
    exact this
  · have h₁ := hl ⟨k + i, by omega⟩
    rw [← Sum.inr_getRight _ (hR i)] at h₁
    simp only [List.get_eq_getElem, List.getElem_drop, Sum.elim_inr] at h₁ ⊢
    exact h₁
  · intro i j hij
    have := ho ⟨k + i, by omega⟩ ⟨k + j, by omega⟩ (by
      rw [← Sum.inr_getRight _ (hR i), ← Sum.inr_getRight _ (hR j)]
      exact hij)
    simp only [Fin.mk_lt_mk] at this
    exact Fin.mk_lt_mk.mpr (by omega)

/-- A linearisation of a concatenation is a linearisation of the left operand followed by
one of the right operand. -/
theorem lin_concat {P Q : Pomset.{u} α} {Λ : List α} (h : (concat P Q).IsLinearization Λ) :
    ∃ Λ₁ Λ₂, Λ = Λ₁ ++ Λ₂ ∧ P.IsLinearization Λ₁ ∧ Q.IsLinearization Λ₂ := by
  obtain ⟨f, hl, ho⟩ := h
  exact lin_sum f hl ho

/-- A linearisation of `P;Q` is a linearisation of `P` followed by one of `Q`. -/
theorem lin_seq {P Q : Pomset.{u} α} {Λ : List α} (h : (seq P Q).IsLinearization Λ) :
    ∃ Λ₁ Λ₂, Λ = Λ₁ ++ Λ₂ ∧ P.IsLinearization Λ₁ ∧ Q.IsLinearization Λ₂ := by
  have hfin : Finite (seq P Q).E := lin_finite h
  have hP : Finite P.E :=
    @Finite.of_injective _ _ hfin (fun a : P.E => (⟨.inl a, Or.inl rfl⟩ : (seq P Q).E))
      fun a b hab => Sum.inl_injective (congrArg Subtype.val hab)
  exact lin_concat (lin_of_iso h (Silmaril.Proofs.Semantics.Pomset.seqOfFinite P Q hP))

/-- Every event label of `P;Q` is an event label of `P` or of `Q`. -/
theorem seq_label {P Q : Pomset.{u} α} (e : (seq P Q).E) :
    (∃ a, (seq P Q).label e = P.label a) ∨ ∃ b, (seq P Q).label e = Q.label b := by
  obtain ⟨a | b, -⟩ := e
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-- Every event label of `P ∥ Q` is an event label of `P` or of `Q`. -/
theorem par_label {P Q : Pomset.{u} α} (e : (par P Q).E) :
    (∃ a, (par P Q).label e = P.label a) ∨ ∃ b, (par P Q).label e = Q.label b := by
  rcases e with a | b
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-! ## Building linearisations -/

/-- A linearisation from an enumeration, checked through its inverse. -/
theorem lin_of_symm {P : Pomset.{u} α} {Λ : List α} (g : Fin Λ.length ≃ P.E)
    (hl : ∀ e, P.label e = Λ.get (g.symm e)) (ho : ∀ e e', P.lt e e' → g.symm e < g.symm e') :
    P.IsLinearization Λ :=
  ⟨g, fun i => by simpa using hl (g i), fun i j h => by simpa using ho _ _ h⟩

theorem lin_ofList_self (l : List α) : (ofList l).IsLinearization l :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ _ h => h⟩

theorem lin_single_self (a : α) : (single.{u} a).IsLinearization [a] :=
  ⟨(Equiv.ofUnique (Fin 1) PUnit : Fin [a].length ≃ PUnit), fun _ => by
    simp [single], fun _ _ h => h.elim⟩

theorem lin_concat_append {P Q : Pomset.{u} α} {Λ₁ Λ₂ : List α} (h₁ : P.IsLinearization Λ₁)
    (h₂ : Q.IsLinearization Λ₂) : (concat P Q).IsLinearization (Λ₁ ++ Λ₂) := by
  obtain ⟨f₁, hl₁, ho₁⟩ := h₁
  obtain ⟨f₂, hl₂, ho₂⟩ := h₂
  let g : Fin (Λ₁ ++ Λ₂).length ≃ P.E ⊕ Q.E :=
    (finCongr List.length_append).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr f₁ f₂))
  have gl : ∀ p, ((g.symm (.inl p) : Fin _) : ℕ) = f₁.symm p := fun p => by simp [g]
  have gr : ∀ q, ((g.symm (.inr q) : Fin _) : ℕ) = Λ₁.length + f₂.symm q := fun q => by
    simp [g]
  have key : ∀ x : P.E ⊕ Q.E, Sum.elim P.label Q.label x = (Λ₁ ++ Λ₂).get (g.symm x) := by
    rintro (p | q)
    · have hb := (f₁.symm p).isLt
      have := hl₁ (f₁.symm p)
      simp only [Equiv.apply_symm_apply] at this
      simp [gl, hb, this]
    · have := hl₂ (f₂.symm q)
      simp only [Equiv.apply_symm_apply] at this
      simp [gr, this]
  have key₂ : ∀ x y : P.E ⊕ Q.E, concatLt P Q x y → g.symm x < g.symm y := by
    rintro (p | q) (p' | q') h
    · have := ho₁ (f₁.symm p) (f₁.symm p') (by simp only [Equiv.apply_symm_apply]; exact h)
      exact Fin.lt_def.mpr (by rw [gl, gl]; exact this)
    · have := (f₁.symm p).isLt
      exact Fin.lt_def.mpr (by rw [gl, gr]; omega)
    · exact h.elim
    · have := ho₂ (f₂.symm q) (f₂.symm q') (by simp only [Equiv.apply_symm_apply]; exact h)
      exact Fin.lt_def.mpr (by rw [gr, gr]; have := Fin.lt_def.mp this; omega)
  refine ⟨g, fun i => ?_, fun i j h => ?_⟩
  · have := key (g i)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  · have := key₂ (g i) (g j) h
    simpa using this

theorem lin_seq_append {P Q : Pomset.{u} α} {Λ₁ Λ₂ : List α} (h₁ : P.IsLinearization Λ₁)
    (h₂ : Q.IsLinearization Λ₂) : (seq P Q).IsLinearization (Λ₁ ++ Λ₂) :=
  lin_of_iso (lin_concat_append h₁ h₂) (Silmaril.Proofs.Semantics.Pomset.isoSymm
    (Silmaril.Proofs.Semantics.Pomset.seqOfFinite P Q (lin_finite h₁)))

/-! ## Lists of events and parallel composition -/

/-- A list of all events, without duplicates, that never lists an event before one of
its predecessors, gives a linearisation. -/
theorem lin_of_list {P : Pomset.{u} α} (es : List P.E) (hnd : es.Nodup) (hall : ∀ e, e ∈ es)
    (hpw : es.Pairwise fun a b => ¬ P.lt b a) : P.IsLinearization (es.map P.label) := by
  classical
  let g : Fin es.length ≃ P.E := List.Nodup.getEquivOfForallMemList es hnd hall
  let c : Fin (es.map P.label).length ≃ Fin es.length := finCongr (by simp)
  refine ⟨c.trans g, fun i => ?_, fun i j h => ?_⟩
  · simp [g, c]
  · change P.lt es[(i : ℕ)] es[(j : ℕ)] at h
    by_contra hji
    rcases (not_lt.mp hji).lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.mp hpw j i (by simpa using j.isLt) (by simpa using i.isLt)
        hlt h
    · have : (j : ℕ) = i := congrArg Fin.val heq
      simp only [this] at h
      exact P.lt_irrefl _ h

/-- A linearisation of `P ∥ Q` interleaves a linearisation of `P` with one of `Q`: tagging
each entry with its side, the left entries linearise `P` and the right ones `Q`. -/
theorem lin_par {P Q : Pomset.{u} α} {Λ : List α} (h : (par P Q).IsLinearization Λ) :
    ∃ τ : List (α ⊕ α), Λ = τ.map (Sum.elim id id) ∧
      P.IsLinearization (τ.filterMap Sum.getLeft?) ∧
      Q.IsLinearization (τ.filterMap Sum.getRight?) := by
  classical
  obtain ⟨f, hl, ho⟩ := h
  let g : Fin Λ.length ≃ P.E ⊕ Q.E := f
  have hl' : ∀ i, Sum.elim P.label Q.label (g i) = Λ.get i := hl
  have ho' : ∀ i j, parLt P Q (g i) (g j) → i < j := ho
  let τ := (List.finRange Λ.length).map fun i => Sum.map P.label Q.label (g i)
  refine ⟨τ, ?_, ?_, ?_⟩
  · apply List.ext_get (by simp [τ])
    intro n h₁ h₂
    simp only [τ, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
    show Λ[n] = Sum.elim id id (Sum.map P.label Q.label (g ⟨n, h₁⟩))
    have := hl' ⟨n, h₁⟩
    simp only [List.get_eq_getElem] at this
    rw [← this]
    cases g ⟨n, h₁⟩ <;> rfl
  · have hτ : τ.filterMap Sum.getLeft? =
        ((List.finRange Λ.length).filterMap fun i => (g i).getLeft?).map P.label := by
      simp only [τ, List.filterMap_map, List.map_filterMap, Function.comp_def, Sum.getLeft?_map]
    rw [hτ]
    refine lin_of_list _ ?_ ?_ ?_
    · refine (List.nodup_finRange _).filterMap fun i j b hi hj => g.injective ?_
      simp only [Option.mem_def, Sum.getLeft?_eq_some_iff] at hi hj
      rw [hi, hj]
    · intro p
      exact List.mem_filterMap.mpr ⟨g.symm (.inl p), List.mem_finRange _, by simp⟩
    · refine (List.pairwise_lt_finRange _).filterMap _ fun i j hij a ha b hb hba => ?_
      simp only [Sum.getLeft?_eq_some_iff] at ha hb
      have := ho' j i (by rw [ha, hb]; exact hba)
      exact absurd hij (not_lt.mpr this.le)
  · have hτ : τ.filterMap Sum.getRight? =
        ((List.finRange Λ.length).filterMap fun i => (g i).getRight?).map Q.label := by
      simp only [τ, List.filterMap_map, List.map_filterMap, Function.comp_def, Sum.getRight?_map]
    rw [hτ]
    refine lin_of_list _ ?_ ?_ ?_
    · refine (List.nodup_finRange _).filterMap fun i j b hi hj => g.injective ?_
      simp only [Option.mem_def, Sum.getRight?_eq_some_iff] at hi hj
      rw [hi, hj]
    · intro q
      exact List.mem_filterMap.mpr ⟨g.symm (.inr q), List.mem_finRange _, by simp⟩
    · refine (List.pairwise_lt_finRange _).filterMap _ fun i j hij a ha b hb hba => ?_
      simp only [Sum.getRight?_eq_some_iff] at ha hb
      have := ho' j i (by rw [ha, hb]; exact hba)
      exact absurd hij (not_lt.mpr this.le)

end Silmaril.Proofs.Semantics.Pomset.Linearization
