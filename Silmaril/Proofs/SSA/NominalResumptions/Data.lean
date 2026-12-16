module

public import Silmaril.SSA.NominalResumptions.Data

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

namespace Proofs

open ResumptionModel Frames
open scoped Pointwise
variable {A : Type} [DecidableEq A] [Infinite A]
  (D : Frames A) {X Y Z : NomSet A}

theorem restrict_injective {B C : Type} [Nominal A B] [Nominal A C]
    (g : B → C) (hg : ∀ (π : FinPerm A) b, g (π • b) = π • g b)
    (hi : Function.Injective g) : Function.Injective (Seg.rmap g hg) := by
  intro b c e
  induction b using Res.ind with | h U b =>
  induction c using Res.ind with | h V c =>
  obtain ⟨π, hp, hπ⟩ := Res.mk_eq_mk.mp e
  have hs : supp (𝔸 := A) b ⊆ supp (g b) := supp_subset (pull_support hi hg (supp_supports (g b)))
  exact Res.mk_eq_mk.mpr ⟨π, hi ((hg π b).trans hp), fun a ha => hπ a (hs ha)⟩

theorem exit_inj (f : X ⟶ Y) (hf : Function.Injective f) :
    Function.Injective (mapExit (P := D.Part.carrier) (arrow f)) :=
  restrict_injective _ _ (fun _ _ h => Prod.ext (hf (congrArg Prod.fst h))
    (congrArg (fun t : Y.carrier × D.Part.carrier => t.2) h))

theorem send_inj (f : X ⟶ Y) (hf : Function.Injective f) : Function.Injective (D.send f) :=
  fun _ _ h => Prod.ext (congrArg (fun e : D.Event Y => e.1) h) (exit_inj D f hf (congrArg Prod.snd h))

theorem push_inj (f : X ⟶ Y) (hf : Function.Injective f) : Function.Injective (D.push f) :=
  fun _ _ h => Prod.ext (congrArg (fun s : D.Data Y => s.1) h)
    ((send_inj D f hf).image_injective (congrArg Prod.snd h))

theorem part_map (f : X ⟶ Y) (o : D.Outcome X) :
    D.part (mapExit (arrow f) o) = D.part o := by
  induction o using Res.ind with | h B x => rfl

theorem push_id (s : D.Data X) : D.push (𝟙 X) s = s := by
  have h : D.send (𝟙 X) = id := by
    funext ⟨i, o⟩
    induction o using Res.ind with | h B x => rfl
  simp [push, h]

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : D.Data X) :
    D.push (f ≫ g) s = D.push g (D.push f s) := by
  have h : D.send (f ≫ g) = D.send g ∘ D.send f := by
    funext ⟨i, o⟩
    induction o using Res.ind with | h B x => rfl
  simp [push, h, Set.image_image]

theorem push_rename (f : X ⟶ Y) (π : FinPerm A) (s : D.Data X) :
    D.push f (π • s) = π • D.push f s := by
  have h (e : D.Event X) : D.send f (π • e) = π • D.send f e :=
    Prod.ext rfl (Seg.smul_rmap (fun z : X.carrier × D.Part.carrier => (f z.1, z.2))
      (fun ρ x => Prod.ext (Hom.map_smul f ρ x.1) rfl) π e.2).symm
  refine Prod.ext rfl ?_
  change D.send f '' ((π • ·) '' s.2) = (π • ·) '' (D.send f '' s.2)
  simp only [Set.image_image, h]

theorem push_exits (f : X ⟶ Y) (s : D.Data X) (p : D.Part) :
    D.exits (D.push f s) p = D.send f '' D.exits s p := by
  ext b
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩
    exact ⟨x, ⟨hx, hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hp⟩

theorem laws_push (f : X ⟶ Y) {s : D.Data X} (h : D.Laws s) : D.Laws (D.push f s) := by
  refine ⟨h.good, fun p => ?_, ?_, ?_⟩
  · rw [push_exits]
    obtain ⟨a, ha⟩ := h.bounded p
    refine ⟨fun k => (a k).map (D.send f), ?_⟩
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨k, hk⟩ := ha e he
    exact ⟨k, by simp [hk]⟩
  · rintro i o ⟨⟨j, v⟩, hv, e⟩
    cases e
    rw [part_map]
    exact h.accept _ _ hv
  · rintro i j o ⟨⟨l, v⟩, hv, e⟩ hc
    cases e
    rw [part_map] at hc
    exact ⟨(j, v), h.copy _ _ _ hv hc, rfl⟩

theorem laws_pull (f : X ⟶ Y) (hf : Function.Injective f) {s : D.Data X}
    (h : D.Laws (D.push f s)) : D.Laws s := by
  refine ⟨h.good, fun p => ?_, fun i o ho => ?_, fun i j o ho hc => ?_⟩
  · obtain ⟨g⟩ := (bounded_iff _).1 (h.bounded p)
    let a : D.exits s p ↪ D.exits (D.push f s) p :=
      ⟨fun e => ⟨D.send f e, ⟨e.val, e.property.1, rfl⟩, e.property.2⟩,
       fun _ _ he => Subtype.ext (send_inj D f hf (congrArg Subtype.val he))⟩
    exact (bounded_iff _).2 ⟨a.trans g⟩
  · rw [← part_map D f o]
    exact h.accept _ _ ⟨(i, o), ho, rfl⟩
  · rw [← part_map D f o] at hc
    obtain ⟨e, he, eq⟩ := h.copy i j (mapExit (arrow f) o) ⟨(i, o), ho, rfl⟩ hc
    have : e = (j, o) := send_inj D f hf eq
    exact this ▸ he

theorem legal_push (f : X ⟶ Y) {s : D.Data X} (h : D.Legal s) : D.Legal (D.push f s) := by
  obtain ⟨b, hb⟩ := h.named
  exact ⟨⟨b, fun π hp => by rw [← push_rename, hb π hp]⟩,
    fun hf π => by rw [← push_rename, h.fixed hf],
    fun π => by rw [← push_rename]; exact laws_push D f (h.laws π)⟩

theorem legal_pull (f : X ⟶ Y) (hf : Function.Injective f) {s : D.Data X}
    (h : D.Legal (D.push f s)) : D.Legal s := by
  obtain ⟨b, hb⟩ := h.named
  exact ⟨⟨b, pull_support (push_inj D f hf) (push_rename D f) hb⟩,
    fun e π => push_inj D f hf ((push_rename D f π s).trans (h.fixed e π)),
    fun π => laws_pull D f hf ((push_rename D f π s).symm ▸ h.laws π)⟩

theorem legal_rename (π : FinPerm A) {s : D.Data X} (h : D.Legal s) : D.Legal (π • s) := by
  obtain ⟨b, hb⟩ := h.named
  exact ⟨⟨b.map π.toEmbedding, by rw [Finset.coe_map]; exact hb.smul π⟩,
    fun e σ => by rw [h.fixed e π, h.fixed e σ], fun σ => by rw [← mul_smul]; exact h.laws _⟩

end Proofs
end Silmaril.SSA.NominalResumptions
