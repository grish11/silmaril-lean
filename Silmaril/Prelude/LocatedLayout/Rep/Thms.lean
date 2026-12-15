module

public import Silmaril.Prelude.LocatedLayout.Rep.Defs
public import Silmaril.Prelude.LocatedLayout.Iso.Thms

/-! # Byte semantics of an alignment-only transport -/

public section
namespace Silmaril.LocatedLayout.LayoutOnlyIso

variable {T U : Type*} {g : T → Layout} {h : U → Layout}
  (i : LayoutOnlyIso g h) (M : LayoutRep.Model U h) (x : T)

@[simp] theorem pull_valid (b : ByteArray) :
    (i.pull M).valid x b ↔ M.valid (i.equiv x) b := Iff.rfl

@[simp] theorem pull_mask : (i.pull M).mask x = M.mask (i.equiv x) := rfl

@[simp] theorem pull_essential (k : Nat) :
    (i.pull M).Essential x k ↔ M.Essential (i.equiv x) k := Iff.rfl

@[simp] theorem pull_meaningful (k : Nat) :
    (i.pull M).meaningful x k = M.meaningful (i.equiv x) k := by
  simp only [LayoutRep.Model.meaningful, pull_mask, i.size_eq x]

@[simp] theorem pull_padding (k : Nat) :
    (i.pull M).padding x k = M.padding (i.equiv x) k := by
  simp only [LayoutRep.Model.padding, pull_mask, i.size_eq x]

theorem pull_precise (p : M.Precise) : (i.pull M).Precise :=
  fun y k hk => p (i.equiv y) k ((i.pull_meaningful M y k).symm.trans hk)

theorem pull_noPadding (p : M.NoPadding) : (i.pull M).NoPadding :=
  ⟨i.pull_precise M p.1, fun y k hk => p.2 (i.equiv y) k ((i.size_eq y) ▸ hk)⟩

/-- Transport cannot make a conservative over-approximation precise. -/
@[simp] theorem pull_precise_iff : (i.pull M).Precise ↔ M.Precise := by
  refine ⟨fun p y k hk => ?_, i.pull_precise M⟩
  obtain ⟨z, rfl⟩ := i.equiv.surjective y
  exact p z k ((i.pull_meaningful M z k).trans hk)

@[simp] theorem pull_noPadding_iff : (i.pull M).NoPadding ↔ M.NoPadding := by
  refine ⟨fun p => ⟨(i.pull_precise_iff M).mp p.1, fun y k hk => ?_⟩, i.pull_noPadding M⟩
  obtain ⟨z, rfl⟩ := i.equiv.surjective y
  exact p.2 z k ((i.size_eq z).symm ▸ hk)

@[simp] theorem selector_encode (s : LayoutRep.Selector M) :
    (i.selector s).encode x = s.encode (i.equiv x) := rfl

end Silmaril.LocatedLayout.LayoutOnlyIso
