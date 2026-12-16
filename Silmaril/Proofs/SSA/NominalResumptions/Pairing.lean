module

public import Silmaril.SSA.NominalResumptions.Pairing

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

variable {A : Type} [DecidableEq A] (T : CategoryTheory.Monad (NomSet A))

theorem injective_atom_unit (hs : PairsAtoms A T) {X : NomSet A} (u v : T.obj X)
    (hu : ∀ π : FinPerm A, π • u = u) (hv : ∀ π : FinPerm A, π • v = v) (hne : u ≠ v) :
    Function.Injective (T.η.app (atoms A)) := by
  obtain ⟨st, he⟩ := hs
  let test : atomPairs A ⟶ T.obj X :=
    { toFun z := if z.1 = z.2 then u else v
      map_smul π z := by
        change (if π z.1 = π z.2 then u else v) = π • (if z.1 = z.2 then u else v)
        by_cases h : z.1 = z.2
        · simp [h, hu]
        · simp [h, π.injective.ne h, hv]
      map_fp _ := rfl }
  have recover : T.η.app (atomPairs A) ≫ T.map test ≫ T.μ.app X = test := by
    rw [← Category.assoc, ← T.η.naturality, Category.assoc, T.left_unit]
    rfl
  intro a b e
  by_contra hab
  have h := (he a a).symm.trans ((congrArg (st a) e).trans (he a b))
  have eq : test (a, a) = test (a, b) := by
    rw [← recover]
    exact congrArg (T.map test ≫ T.μ.app X).toFun h
  exact hne (by simpa [test, hab] using eq)

variable [Infinite A] {H : NomSet A} (fit : Early.Compatibility H) (K : Type)
open scoped Pointwise

private def silentMeta (S : Set H.carrier) (hs : ∀ π : FinPerm A, π • S = S) : Early.Meta H :=
  ⟨(S, ∅, ∅, ∅), ∅, by intro π _; simp [hs]⟩

private theorem silent_good (S : Set H.carrier) (hs : ∀ π : FinPerm A, π • S = S) :
    Early.Metadata fit K (silentMeta S hs) where
  finite_ok h := h.elim
  infinite_ok h := h.elim
  sub h := h.elim
  prefixFin _ _ _ _ h := h.elim
  prefixInf _ _ _ _ h := h.elim
  startD _ _ _ _ h := h.elim
  startA _ _ _ _ h := h.elim
  startInf _ _ _ _ h := h.elim
  boundedD _ := ⟨fun _ => none, fun _ h => h.elim⟩
  boundedA _ := ⟨fun _ => none, fun z h => by cases z <;> exact h.elim⟩

private def silent (Y : NomSet A) (S : Set H.carrier) (hs : ∀ π : FinPerm A, π • S = S) :
    (Early.frames fit K true).Segment Y := by
  let D := Early.frames fit K true
  refine ⟨(silentMeta S hs, ∅), (D.fixed_iff rfl _).mpr ⟨?_, ?_⟩⟩
  · intro π
    refine Prod.ext (Subtype.ext ?_) Set.smul_set_empty
    change π • (S, ∅, ∅, ∅) = (show Early.RawMeta H from (S, ∅, ∅, ∅))
    simp [hs]
  · exact ⟨silent_good fit K S hs, fun _ => ⟨fun _ => none, fun _ h => h.1.elim⟩,
      fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩

theorem fixed_nontrivial (h : H) (Y : NomSet A) :
    Nontrivial ((Early.frames fit K true).functor.obj Y).carrier := by
  let u := silent fit K Y ∅ (fun _ => Set.smul_set_empty)
  let v := silent fit K Y Set.univ (fun _ => Set.smul_set_univ)
  refine ⟨u, v, fun e => ?_⟩
  have eq : (∅ : Set H.carrier) = Set.univ := congrArg (fun s => Early.fault s.val.1) e
  exact Set.notMem_empty h (eq.symm ▸ Set.mem_univ h)

theorem fixed_no_pairing (h : H) {Y : NomSet A}
    (e : T.obj (atoms A) ≅ (Early.frames fit K true).functor.obj Y) : ¬ PairsAtoms A T := by
  intro hs
  have := fixed_nontrivial fit K h Y
  obtain ⟨u, v, hne⟩ := exists_pair_ne ((Early.frames fit K true).functor.obj Y).carrier
  have invariant (z : (Early.frames fit K true).functor.obj Y) (π : FinPerm A) :
      π • e.inv z = e.inv z := by
    rw [← Hom.map_smul]
    exact congrArg e.inv.toFun (Subtype.ext (z.property.fixed rfl π))
  have inj := injective_atom_unit T hs (e.inv u) (e.inv v) (invariant u) (invariant v)
    ((injective_of_mono e.inv).ne hne)
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  have eq := (Early.frames fit K true).atom_constant rfl (T.η.app (atoms A) ≫ e.hom) a b
  exact hab (inj (injective_of_mono e.hom eq))

end Proofs
end Silmaril.SSA.NominalResumptions
