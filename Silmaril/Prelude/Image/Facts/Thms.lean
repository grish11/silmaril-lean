module

public import Silmaril.Prelude.Image.Facts.Defs
public import Silmaril.Prelude.Read.Thms

/-! # Reducing observation facts to predicates of values -/

public section

namespace Silmaril

universe u v w x
variable {S : Type u} {V : Type v} [Image V S] {s : S} {v : V} {p : V → Prop}

theorem Image.satisfies_iff (h : CanonImage s v) : Satisfies s p ↔ p v :=
  ⟨fun ⟨_, k, hp⟩ => h.only k.mem ▸ hp, fun hp => ⟨v, h, hp⟩⟩

theorem Image.satisfies_iff_of_atom (h : IsAtom V s) :
    Satisfies s p ↔ ∃ v, IsImage s v ∧ p v :=
  ⟨fun ⟨v, k, hp⟩ => ⟨v, k.mem, hp⟩, fun ⟨v, hv, hp⟩ => ⟨v, h.canonImage hv, hp⟩⟩

theorem Image.satisfies_iff_canon [Canon V S] : Satisfies s p ↔ p (canon V s) :=
  satisfies_iff (Canon.image s)

theorem canonImage_iff_canon [Canon V S] : CanonImage s v ↔ canon V s = v :=
  ⟨fun h => h.only (Canon.image s).mem, fun e => e ▸ Canon.image s⟩

theorem Image.appends_iff {T : Type w} {U : Type x} [Append V] [Image V T] [Image V U]
    [Canon V S] [Canon V T] [Canon V U] (a : S) (b : T) (c : U) :
    Appends V a b c ↔ canon V c = canon V a ++ canon V b := by
  rw [Appends, satisfies_iff_canon, satisfies_iff_canon, canonImage_iff_canon]

end Silmaril
