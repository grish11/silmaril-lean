module

public import Silmaril.Logic.WhileInstitution.Effects.Defs
import Silmaril.Proofs.Logic.WhileInstitution.Effects.Transport

/-! # Refinement, static race warnings and resource renaming -/

public section

namespace Silmaril.Logic.WhileInstitution.Effects

universe u
variable {I : Type u} {T R S : Type} {o : I → Execution T R} {A B : I → Prop}
variable {F G : Footprint T R} {x : R} {k : Kind}

/-! ## Restricting the executions of a fixed observation map -/

theorem may_mono (h : Refines A B) : May o A k x → May o B k x :=
  fun ⟨i, hi, he⟩ => ⟨i, h hi, he⟩

theorem must_anti (h : Refines A B) : Must o B k x → Must o A k x :=
  fun m i hi => m i (h hi)

theorem must_implies_may (h : ∃ i, A i) : Must o A k x → May o A k x := by
  obtain ⟨i, hi⟩ := h
  exact fun m => ⟨i, hi, m i hi⟩

theorem mayRace_mono (h : Refines A B) : MayRace o A x → MayRace o B x :=
  fun ⟨i, hi, hr⟩ => ⟨i, h hi, hr⟩

theorem raceFree_anti (h : Refines A B) : RaceFree o B x → RaceFree o A x :=
  fun safe r => safe (mayRace_mono h r)

/-! ## Static summaries -/

theorem may_iff_footprint : May o A k x ↔ ∃ t, footprint o A t k x :=
  Proofs.Logic.WhileInstitution.Effects.may_iff_footprint

theorem footprint_mono (h : Refines A B) : (footprint o A).Included (footprint o B) :=
  fun _ _ _ ⟨i, hi, he⟩ => ⟨i, h hi, he⟩

theorem covers_anti (h : Refines A B) : Covers o B F → Covers o A F :=
  fun cover _ _ _ he => cover (footprint_mono h he)

theorem staticMayRace_mono (h : F.Included G) : StaticMayRace F x → StaticMayRace G x :=
  fun ⟨t, u, a, b, htu, hk, ha, hb⟩ => ⟨t, u, a, b, htu, hk, h ha, h hb⟩

theorem mayRace_static (h : Covers o A F) : MayRace o A x → StaticMayRace F x :=
  Proofs.Logic.WhileInstitution.Effects.mayRace_static h

theorem raceFree_of_no_warning (h : Covers o A F) : ¬ StaticMayRace F x → RaceFree o A x :=
  fun safe r => safe (mayRace_static h r)

/-! ## Pointwise resource renaming, with unchanged execution indices -/

variable (f : R → S) (p : Execution T R)

theorem Execution.rename_id : p.rename id = p := rfl

theorem Execution.rename_comp {U : Type} (g : S → U) :
    (p.rename f).rename g = p.rename (g ∘ f) := rfl

theorem Execution.accesses_rename (y : S) :
    (p.rename f).Accesses k y ↔ ∃ x, p.Accesses k x ∧ f x = y :=
  Proofs.Logic.WhileInstitution.Effects.accesses_rename f p y

theorem footprint_rename (t : T) (y : S) :
    footprint (Execution.rename f ∘ o) A t k y ↔ (footprint o A).rename f t k y :=
  Proofs.Logic.WhileInstitution.Effects.footprint_rename f t y

theorem covers_rename (h : Covers o A F) :
    Covers (Execution.rename f ∘ o) A (F.rename f) := by
  intro t k y he
  obtain ⟨z, hz, hf⟩ := (footprint_rename f t y).mp he
  exact ⟨z, h hz, hf⟩

/-- May-access is exactly the direct image, even when names collide. -/
theorem may_rename_image (y : S) :
    May (Execution.rename f ∘ o) A k y ↔ ∃ x, May o A k x ∧ f x = y := by
  simp only [May, Function.comp_apply, Execution.accesses_rename]
  exact ⟨fun ⟨i, hi, z, hz, hf⟩ => ⟨z, ⟨i, hi, hz⟩, hf⟩,
    fun ⟨z, ⟨i, hi, hz⟩, hf⟩ => ⟨i, hi, z, hz, hf⟩⟩

/-- The preimage witness for a must-access can depend on the execution. -/
theorem must_rename_fiber (y : S) :
    Must (Execution.rename f ∘ o) A k y ↔ ∀ i, A i → ∃ x, (o i).Accesses k x ∧ f x = y := by
  simp only [Must, Function.comp_apply, Execution.accesses_rename]

theorem may_rename : May o A k x → May (Execution.rename f ∘ o) A k (f x) :=
  fun m => (may_rename_image f _).mpr ⟨x, m, rfl⟩

theorem must_rename : Must o A k x → Must (Execution.rename f ∘ o) A k (f x) :=
  fun m i hi => (Execution.accesses_rename f (o i) _).mpr ⟨x, m i hi, rfl⟩

theorem Execution.race_rename : p.Race x → (p.rename f).Race (f x) :=
  fun ⟨e, d, ⟨he, hd, hk⟩, hc⟩ => ⟨e, d, ⟨congrArg f he, congrArg f hd, hk⟩, hc⟩

theorem mayRace_rename : MayRace o A x → MayRace (Execution.rename f ∘ o) A (f x) :=
  fun ⟨i, hi, hr⟩ => ⟨i, hi, Execution.race_rename f (o i) hr⟩

theorem staticMayRace_rename : StaticMayRace F x → StaticMayRace (F.rename f) (f x) :=
  fun ⟨t, u, a, b, ht, hk, ha, hb⟩ => ⟨t, u, a, b, ht, hk, ⟨x, ha, rfl⟩, ⟨x, hb, rfl⟩⟩

variable {f}

theorem Execution.accesses_rename_iff (h : Function.Injective f) :
    (p.rename f).Accesses k (f x) ↔ p.Accesses k x := by
  simp [Execution.accesses_rename, h.eq_iff]

theorem may_rename_iff (h : Function.Injective f) :
    May (Execution.rename f ∘ o) A k (f x) ↔ May o A k x := by
  simp only [May, Function.comp_apply, Execution.accesses_rename_iff _ h]

theorem must_rename_iff (h : Function.Injective f) :
    Must (Execution.rename f ∘ o) A k (f x) ↔ Must o A k x := by
  simp only [Must, Function.comp_apply, Execution.accesses_rename_iff _ h]

theorem Execution.race_rename_iff (h : Function.Injective f) :
    (p.rename f).Race (f x) ↔ p.Race x := by
  simp only [Race, Conflict, Concurrent, rename, Function.comp_apply, h.eq_iff]

theorem mayRace_rename_iff (h : Function.Injective f) :
    MayRace (Execution.rename f ∘ o) A (f x) ↔ MayRace o A x := by
  simp only [MayRace, Function.comp_apply, Execution.race_rename_iff _ h]

theorem raceFree_rename_iff (h : Function.Injective f) :
    RaceFree (Execution.rename f ∘ o) A (f x) ↔ RaceFree o A x := by
  simp only [RaceFree, mayRace_rename_iff h]

theorem staticMayRace_rename_iff (h : Function.Injective f) :
    StaticMayRace (F.rename f) (f x) ↔ StaticMayRace F x := by
  simp [StaticMayRace, Footprint.rename, h.eq_iff]

end Silmaril.Logic.WhileInstitution.Effects
