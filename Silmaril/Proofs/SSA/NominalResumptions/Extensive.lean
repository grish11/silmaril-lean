module

public import Silmaril.SSA.NominalResumptions.Sums

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open Calco2019.Maybe
variable {A I : Type} {F : I → NomSet A}

private def Points (F : I → NomSet A) := Σ i, (F i).carrier

private instance : Nominal A (Points F) where
  smul π z := ⟨z.1, π • z.2⟩
  one_smul z := congrArg (Sigma.mk z.1) (one_smul _ z.2)
  mul_smul π σ z := congrArg (Sigma.mk z.1) (mul_smul π σ z.2)
  exists_supports z := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := A) z.2
    exact ⟨s, fun π h => congrArg (Sigma.mk z.1) (hs π h)⟩

private abbrev standard (F : I → NomSet A) : Cofan F :=
  Cofan.mk (f := F) (nominalSet A (Points F)) fun i => ⟨fun x => ⟨i, x⟩, fun _ _ => rfl, fun _ => rfl⟩

private def join (c : Cofan F) : (standard F).pt ⟶ c.pt :=
  ⟨fun z => c.inj z.1 z.2, fun π z => Hom.map_smul (c.inj z.1) π z.2, fun _ => rfl⟩

private def standardColimit (F : I → NomSet A) : IsColimit (standard F) :=
  Cofan.IsColimit.mk _ join (fun _ _ => rfl)
    (fun _ _ h => Hom.ext fun z => HeapSlice.congr_apply (h z.1) z.2)

private noncomputable def fromPartition (c : Cofan F) (h : Function.Bijective (join c)) :
    IsColimit c :=
  (standardColimit F).ofIsoColimit (Cofan.ext (HeapAccessible.bijection _ h) (fun _ => rfl))

private theorem partition (c : Cofan F) (hc : IsColimit c) : Function.Bijective (join c) := by
  let e := (standardColimit F).coconePointUniqueUpToIso hc
  have he : e.hom = join c := by
    apply (standardColimit F).hom_ext
    rintro ⟨i⟩
    exact (standardColimit F).comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
  rw [← he]
  exact ⟨injective_of_mono _, fun x => ⟨e.inv x, HeapSlice.congr_apply e.inv_hom_id x⟩⟩

private theorem injection (c : Cofan F) (hc : IsColimit c) (i : I) : Function.Injective (c.inj i) :=
  fun x y h => eq_of_heq (Sigma.mk.inj ((partition c hc).1 (a₁ := ⟨i, x⟩) (a₂ := ⟨i, y⟩) h)).2

private theorem separate (c : Cofan F) (hc : IsColimit c) :
    Pairwise (fun i j => Calco2019.Maybe.Disjoint (c.inj i) (c.inj j)) := by
  intro i j hij B f g he
  refine ⟨initialOfEmpty fun x => ?_⟩
  have e := (partition c hc).1 (a₁ := ⟨i, f x⟩) (a₂ := ⟨j, g x⟩) (HeapSlice.congr_apply he x)
  exact hij (congrArg Sigma.fst e)

private theorem pullback_sum (c : Cofan F) (hc : IsColimit c) {X : NomSet A} (f : X ⟶ c.pt) :
    Nonempty (PullbackCofan c f) := by
  let U i := PB.obj f (c.inj i)
  let d := Cofan.mk X (fun i => PB.left f (c.inj i))
  refine ⟨⟨U, _, _, fun i => PB.isPullback f (c.inj i), fromPartition d ⟨?_, ?_⟩⟩⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have eq : a.val.fst = b.val.fst := h
    have he : c.inj i a.val.snd = c.inj j b.val.snd :=
      a.property.symm.trans ((congrArg f.toFun eq).trans b.property)
    obtain ⟨rfl, hh⟩ := Sigma.mk.inj ((partition c hc).1 (a₁ := ⟨i, a.val.snd⟩) (a₂ := ⟨j, b.val.snd⟩) he)
    exact congrArg (Sigma.mk i) (Subtype.ext (HeapSlice.Split.Pair.ext eq (eq_of_heq hh)))
  · intro x
    obtain ⟨⟨i, y⟩, h⟩ := (partition c hc).2 (f x)
    exact ⟨⟨i, PB.mk f (c.inj i) x y h.symm⟩, rfl⟩

variable [DecidableEq A] {X Y : NomSet A}

private theorem injection_of_complement (f : X ⟶ Y) (h : Nonempty (Complement f)) :
    Function.Injective f := by
  obtain ⟨d⟩ := h
  let g := BinaryCofan.IsColimit.desc d.colimit (left (Y := d.other)) (right (X := X))
  have e : f ≫ g = left := BinaryCofan.IsColimit.inl_desc d.colimit _ _
  intro x y eq
  exact Sum.inl.inj ((HeapSlice.congr_apply e x).symm.trans
    ((congrArg g.toFun eq).trans (HeapSlice.congr_apply e y)))

private theorem complement (f : X ⟶ Y) (hf : Function.Injective f) : Nonempty (Complement f) := by
  let P : Predicate Y :=
    ⟨fun y => ¬ Predicate.range f y, fun π y h k => h ((Predicate.smul_iff _ π y).mp k)⟩
  let g := split f P.incl
  have hg : Function.Bijective g := by
    constructor
    · rintro (a | a) (b | b) e
      · exact congrArg Sum.inl (hf e)
      · exact (b.property ⟨a, e⟩).elim
      · exact (a.property ⟨b, e.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext e)
    · intro y
      by_cases h : Predicate.range f y
      · obtain ⟨x, hx⟩ := h
        exact ⟨.inl x, hx⟩
      · exact ⟨.inr ⟨y, h⟩, rfl⟩
  let e := HeapAccessible.bijection g hg
  refine ⟨⟨P.sub, P.incl, ((sums A).isColimit X P.sub).ofIsoColimit (BinaryCofan.ext e ?_ ?_)⟩⟩
  · exact (Iso.eq_comp_inv e).2 rfl
  · exact (Iso.eq_comp_inv e).2 rfl

private theorem union {G : ℕ → NomSet A} [HasCoproduct G] (f : ∀ n, G n ⟶ X)
    (hc : ∀ n, Nonempty (Complement (f n))) (hd : Pairwise (fun i j => Calco2019.Maybe.Disjoint (f i) (f j))) :
    Nonempty (Complement (Sigma.desc f)) := by
  apply complement
  intro x y e
  have h := (partition (colimit.cocone (Discrete.functor G)) (colimit.isColimit _)).2
  obtain ⟨⟨i, a⟩, rfl⟩ := h x
  obtain ⟨⟨j, b⟩, rfl⟩ := h y
  change (Sigma.ι G i ≫ Sigma.desc f) a = (Sigma.ι G j ≫ Sigma.desc f) b at e
  rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc] at e
  by_cases eq : i = j
  · subst j
    rw [injection_of_complement (f i) (hc i) e]
  · obtain ⟨hI⟩ := hd eq _ _ (PB.comm (f i) (f j))
    exact (hI.to (empty A) (PB.mk _ _ a b e)).elim

theorem hyperextensive : Hyperextensive (NomSet A) := by
  have := HeapAccessible.hasColimits A Unit
  exact ⟨fun c hc i => mono_of_injective _ (injection c hc i), separate, pullback_sum, union⟩

end Proofs
end Silmaril.SSA.NominalResumptions
