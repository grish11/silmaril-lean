module

public import Silmaril.SSA.NominalResumptions.Nodes

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open ResumptionModel
variable {A : Type} [DecidableEq A] (Fml X : NomSet A) {Y Z : NomSet A}

omit [DecidableEq A] in
private theorem raw_inj (f : Y ⟶ Z) (hf : Function.Injective f) :
    Function.Injective (RawHead.map (𝔸 := A) (Fml := Fml.carrier) (X := X.carrier) f) := by
  rintro (x | ⟨k, a, r⟩) (y | ⟨k', a', r'⟩) e
  · exact congrArg _ (RawHead.ret.inj e)
  · cases e
  · cases e
  · obtain ⟨rfl, ha, hr⟩ := RawHead.op.inj e
    cases eq_of_heq ha
    have q : r = r' := funext fun v => hf (congrFun (eq_of_heq hr) v)
    rw [q]

theorem heads_inj : KeepsInjections (heads Fml X) :=
  fun f hf _ _ e => Subtype.ext (raw_inj Fml X f hf (congrArg Subtype.val e))

private theorem lift_head (e : Head A Fml X Y) (P : Predicate Y)
    (v : RawHead A Fml X P.sub.carrier) (hv : v.map P.incl = e.val) :
    e ∈ Set.range ((heads Fml X).map P.incl) := by
  obtain ⟨s, hs⟩ := e.property
  have hv' : Supports (↑s : Set A) v := pull_support
    (raw_inj Fml X P.incl Subtype.val_injective) (RawHead.map_rename (arrow P.incl)) (hv ▸ hs)
  exact ⟨⟨v, s, hv'⟩, Subtype.ext hv⟩

theorem heads_small {κ : Cardinal.{0}} [Fact κ.IsRegular]
    (ha : HasCardinalLT (FinPerm A) κ) (hr : HasCardinalLT (Responses A) κ) :
    SmallInputs (heads Fml X) κ := by
  apply smallInputs_of_uses _ ha
  rintro Y ⟨(_ | ⟨k, a, r⟩), he⟩
  · refine ⟨Empty, Empty.elim, hr.of_injective Empty.elim (fun a => a.elim), fun P _ => ?_⟩
    exact lift_head Fml X _ P (.ret _) rfl
  · refine ⟨ThrKind.Ret A k, r, hr.of_injective (Sigma.mk k) ?_, fun P h => ?_⟩
    · exact fun _ _ e => eq_of_heq (Sigma.mk.inj e).2
    · exact lift_head Fml X _ P (.op k a (fun v => ⟨r v, h v⟩)) rfl

end Proofs
end Silmaril.SSA.NominalResumptions
