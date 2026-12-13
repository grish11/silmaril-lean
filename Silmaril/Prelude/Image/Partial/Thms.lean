module

public import Silmaril.Prelude.Image.Partial.Defs
public import Silmaril.Prelude.Image.Thms

/-! # A partial evaluator recognizes empty and singleton images -/

public section

namespace Silmaril

universe u v
variable {S : Type u} {V : Type v} [Image V S] {s : S}

theorem noImage_iff : NoImage V s ↔ ¬ HasImage V s :=
  ⟨fun h ⟨v, hv⟩ => h.absent v hv, fun h => ⟨fun v hv => h ⟨v, hv⟩⟩⟩

theorem NoImage.isAtom (h : NoImage V s) : IsAtom V s :=
  ⟨fun hv _ => (h.absent _ hv).elim⟩

theorem PartialCanon.value_unique (f g : PartialCanon V S) (s : S) :
    f.value? s = g.value? s := by
  apply Option.ext
  intro v
  exact (f.spec s v).symm.trans (g.spec s v)

variable [PartialCanon V S]

theorem PartialCanon.isAtom (s : S) : IsAtom V s :=
  ⟨fun a b => Option.some.inj (((spec s _).1 a).symm.trans ((spec s _).1 b))⟩

theorem canon?_eq_some_iff (s : S) (v : V) : canon? V s = some v ↔ CanonImage s v :=
  ⟨fun h => (PartialCanon.isAtom s).canonImage ((PartialCanon.spec s v).2 h),
   fun h => (PartialCanon.spec s v).1 h.mem⟩

theorem canon?_eq_none_iff (s : S) : canon? V s = none ↔ NoImage V s := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h => ⟨fun v hv => h v ((PartialCanon.spec s v).1 hv)⟩,
    fun h v e => h.absent v ((PartialCanon.spec s v).2 e)⟩

end Silmaril
